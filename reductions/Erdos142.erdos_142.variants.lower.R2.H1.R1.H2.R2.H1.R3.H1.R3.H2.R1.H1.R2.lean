import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1
import Mathlib

/-!
A maximal packing of disjoint three-term progressions leaves at most r₃(N) unused
points. Apply this twice, first in the original set, then among the centers.
At most 4 r₃(N) points are lost, after accounting for the three points carried
by each discarded center. Each remaining outer center supplies nine distinct
points. Split the outer centers according to whether their three inner common
differences agree. In the regular grids the two common differences cannot
both be among the first four multiples of any positive integer: such a
grid contains a four-term progression. The two resulting estimates suffice.

The extremal-cardinality and positive-step lemmas come from the merged
`Erdos142.erdos_142.variants.lower.R2` reduction; the converse
`free_of_noAP` comes from its `H1.R1` reduction.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R2

open Finset Erdos142

/-- A cubic estimate for disjoint nine-point grids whose three inner rows
have the same common difference. -/
def H1 : Prop :=
  let row (b t : ℕ) : Finset ℕ := {b - t, b, b + t}
  let packs (U V : Finset ℕ) (d : ℕ → ℕ) : Prop :=
    (∀ b ∈ V, 0 < d b ∧ d b ≤ b ∧ row b (d b) ⊆ U) ∧
    ∀ b ∈ V, ∀ c ∈ V, b ≠ c → Disjoint (row b (d b)) (row c (d c))
  ∃ K : ℕ, ∀ (N : ℕ) (A B C : Finset ℕ) (d e : ℕ → ℕ), 0 < N →
    A ⊆ Icc 1 N → (A : Set ℕ).IsAPOfLengthFree 4 →
    packs A B d → packs B C e →
    (∀ c ∈ C, d (c - e c) = d c ∧ d c = d (c + e c)) →
    (∀ c ∈ C, ∀ t > 0, ∀ u ∈ Icc 1 4, ∀ v ∈ Icc 1 4,
      d c ≠ u * t ∨ e c ≠ v * t) →
    C.card ^ 3 ≤ K * N * (r 3 N) ^ 2

/-- A cubic estimate for disjoint nine-point configurations whose three
inner common differences are not all equal. -/
def H2 : Prop :=
  let row (b t : ℕ) : Finset ℕ := {b - t, b, b + t}
  let packs (U V : Finset ℕ) (d : ℕ → ℕ) : Prop :=
    (∀ b ∈ V, 0 < d b ∧ d b ≤ b ∧ row b (d b) ⊆ U) ∧
    ∀ b ∈ V, ∀ c ∈ V, b ≠ c → Disjoint (row b (d b)) (row c (d c))
  ∃ K : ℕ, ∀ (N : ℕ) (A B C : Finset ℕ) (d e : ℕ → ℕ), 0 < N →
    A ⊆ Icc 1 N → (A : Set ℕ).IsAPOfLengthFree 4 →
    packs A B d → packs B C e →
    (∀ c ∈ C, ¬ (d (c - e c) = d c ∧ d c = d (c + e c))) →
    C.card ^ 3 ≤ K * N * (r 3 N) ^ 2

theorem packing {N : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
    ∃ (B : Finset ℕ) (d : ℕ → ℕ),
      ((∀ b ∈ B, 0 < d b ∧ d b ≤ b ∧ ({b - d b, b, b + d b} : Finset ℕ) ⊆ A) ∧
        ∀ b ∈ B, ∀ c ∈ B, b ≠ c →
          Disjoint ({b - d b, b, b + d b} : Finset ℕ) {c - d c, c, c + d c}) ∧
      A.card ≤ 3 * B.card + r 3 N := by
  classical
  induction A using Finset.strongInductionOn
  case' _ A ih =>
    by_cases hfree : (A : Set ℕ).IsAPOfLengthFree 3
    · refine ⟨∅, fun _ ↦ 0, by simp, ?_⟩
      simpa using OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hA hfree
    have hex : ∃ x t : ℕ, 0 < t ∧ ∀ i < 3, x + i*t ∈ A := by
      by_contra h
      exact hfree (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide) h)
    obtain ⟨x, t, ht, hx⟩ := hex
    let z := x + t
    let T : Finset ℕ := {z - t, z, z + t}
    have h0 : z - t = x := by dsimp [z]; omega
    have hzT : z ∈ T := by simp [T]
    have hTA : T ⊆ A := by
      intro b hb
      simp only [T, mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · simpa [h0] using hx 0 (by decide)
      · simpa [z] using hx 1 (by decide)
      · rw [show z + t = x + 2*t by dsimp [z]; omega]
        exact hx 2 (by decide)
    have hcard : T.card = 3 := by
      have h₁ : z-t ≠ z := by dsimp [z]; omega
      have h₂ : z-t ≠ z+t := by omega
      have h₃ : z ≠ z+t := by omega
      simp [T, h₁, h₂, Finset.card_pair h₃]
    have hsub : A \ T ⊆ A := sdiff_subset
    have hdiff : A \ T ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, by
      intro h
      have hmem : z ∈ A \ T := by rw [h]; exact hTA hzT
      exact (mem_sdiff.mp hmem).2 hzT⟩
    obtain ⟨B, d, ⟨hb, hdis⟩, hbound⟩ := ih (A \ T) hdiff (hsub.trans hA)
    have hout (b) (bb : b ∈ B) : b ≠ z := by
      have hmem := (hb b bb).2.2 (show b ∈ ({b - d b, b, b + d b} : Finset ℕ) by simp)
      exact fun he ↦ (mem_sdiff.mp hmem).2 (he ▸ hzT)
    have hzB : z ∉ B := fun hz ↦ hout _ hz rfl
    let f (b : ℕ) := if b = z then t else d b
    have hold (b) (bb : b ∈ B) : f b = d b := if_neg (hout b bb)
    have hnew : f z = t := if_pos rfl
    have hsep (b) (bb : b ∈ B) :
        Disjoint T ({b - d b, b, b + d b} : Finset ℕ) := by
      exact Finset.disjoint_left.mpr fun _ hT hrow ↦ (mem_sdiff.mp ((hb b bb).2.2 hrow)).2 hT
    refine ⟨insert z B, f, ⟨?_, ?_⟩, ?_⟩
    · intro b h
      rcases mem_insert.mp h with rfl | bb
      · rw [hnew]
        exact ⟨ht, by dsimp [z]; omega, hTA⟩
      · rw [hold b bb]
        exact ⟨(hb b bb).1, (hb b bb).2.1, (hb b bb).2.2.trans hsub⟩
    · intro b h₁ c h₂ hne
      rcases mem_insert.mp h₁ with rfl | bb <;> rcases mem_insert.mp h₂ with rfl | cc
      · exact (hne rfl).elim
      · rw [hnew, hold _ cc]
        exact hsep _ cc
      · rw [hnew, hold _ bb]
        exact (hsep _ bb).symm
      · rw [hold _ bb, hold _ cc]
        exact hdis _ bb _ cc hne
    · rw [card_insert_of_notMem hzB]
      have := card_sdiff_add_card_eq_card hTA
      omega

theorem grid_obstruction {A : Finset ℕ} (hfree : (A : Set ℕ).IsAPOfLengthFree 4)
    {x d e : ℕ} (grid : ∀ i < 3, ∀ j < 3, x + i*d + j*e ∈ A)
    {t : ℕ} (ht : 0 < t) {u v : ℕ} (hu : u ∈ Icc 1 4) (hv : v ∈ Icc 1 4) :
    d ≠ u*t ∨ e ≠ v*t := by
  by_contra! eqs
  have certificate : ∀ u ∈ Icc 1 4, ∀ v ∈ Icc 1 4,
      ∃ a ∈ range 17, ∃ s ∈ Icc 1 6, ∀ i ∈ range 4,
        ∃ h ∈ range 3, ∃ k ∈ range 3, a+i*s = h*u+k*v := by decide
  obtain ⟨a, -, s, hs, step⟩ := certificate u hu v hv
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide) hfree
  refine ⟨x+a*t, s*t, Nat.mul_pos (mem_Icc.mp hs).1 ht, ?_⟩
  intro i hi
  obtain ⟨h, hh, k, hk, eq⟩ := step i (mem_range.mpr hi)
  change x+a*t+i*(s*t) ∈ A
  have heq : x+a*t+i*(s*t) = x+h*d+k*e := by
    rw [eqs.1, eqs.2]
    linear_combination (norm := ring) t * eq
  rw [heq]
  exact grid h (mem_range.mp hh) k (mem_range.mp hk)

theorem regular_grid {A B : Finset ℕ} {d : ℕ → ℕ} {c e : ℕ}
    (rows : ∀ b ∈ B, 0 < d b ∧ d b ≤ b ∧ ({b-d b, b, b+d b} : Finset ℕ) ⊆ A)
    (he : e ≤ c) (outer : ({c-e,c,c+e} : Finset ℕ) ⊆ B)
    (regular : d (c-e) = d c ∧ d c = d (c+e)) :
    ∀ i < 3, ∀ j < 3, c-e-d c + i*d c + j*e ∈ A := by
  have terms (b t : ℕ) (ht : t ≤ b) (i : ℕ) (hi : i < 3) :
      b-t+i*t ∈ ({b-t,b,b+t} : Finset ℕ) := by
    interval_cases i <;> simp <;> omega
  have left := (rows _ (outer (by simp : c-e ∈ ({c-e,c,c+e} : Finset ℕ)))).2.1
  rw [regular.1] at left
  intro i hi j hj
  let b := c-e+j*e
  have hb : b ∈ B := outer (terms _ _ he _ hj)
  have eq : d b = d c := by
    change d (c-e+j*e) = d c
    interval_cases j
    · simpa using regular.1
    · congr 1
      omega
    · have : c-e+2*e = c+e := by omega
      rw [this, ← regular.2]
  have mem := (rows b hb).2.2 (terms b (d b) (rows b hb).2.1 i hi)
  rw [eq] at mem
  convert mem using 1
  dsimp [b]
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1.H1 := by
  classical
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  let K := max K₁ K₂
  refine ⟨22^3 * (K+1), ?_⟩
  intro N A hN hA hfree
  obtain ⟨B, d, pB, boundA⟩ := packing A hA
  have hBA : B ⊆ A := fun b hb ↦ (pB.1 b hb).2.2 (by simp)
  obtain ⟨C, e, pC, boundB⟩ := packing B (hBA.trans hA)
  let good (c : ℕ) := d (c-e c) = d c ∧ d c = d (c+e c)
  let G := C.filter good
  let J := C.filter (fun c ↦ ¬good c)
  have restrict (U : Finset ℕ) (sub : U ⊆ C) :
      (∀ b ∈ U, 0 < e b ∧ e b ≤ b ∧ ({b-e b,b,b+e b} : Finset ℕ) ⊆ B) ∧
       ∀ b ∈ U, ∀ c ∈ U, b ≠ c →
         Disjoint ({b-e b,b,b+e b} : Finset ℕ) {c-e c,c,c+e c} :=
    ⟨fun _ hb ↦ pC.1 _ (sub hb), fun _ hb _ hc ↦ pC.2 _ (sub hb) _ (sub hc)⟩
  have gsub : G ⊆ C := filter_subset _ _
  have jsub : J ⊆ C := filter_subset _ _
  have hg := h₁ N A B G d e hN hA hfree pB (restrict G gsub)
    (fun _ hc ↦ (mem_filter.mp hc).2) (by
      intro c hc t ht u hu v hv
      have cRow := pC.1 c (gsub hc)
      exact grid_obstruction hfree (regular_grid pB.1 cRow.2.1 cRow.2.2 (mem_filter.mp hc).2)
        ht hu hv)
  have hj := h₂ N A B J d e hN hA hfree pB (restrict J jsub) (fun _ hc ↦ (mem_filter.mp hc).2)
  let M := max G.card J.card
  have hcap : M^3 ≤ K * N * (r 3 N)^2 := by
    rcases le_total G.card J.card with le | le
    · rw [show M = J.card from max_eq_right le]
      exact hj.trans (by dsimp [K]; gcongr; exact le_max_right _ _)
    · rw [show M = G.card from max_eq_left le]
      exact hg.trans (by dsimp [K]; gcongr; exact le_max_left _ _)
  have partition : G.card + J.card = C.card := card_filter_add_card_filter_not good
  have hsize : A.card ≤ 18*M + 4*r 3 N := by dsimp [M]; omega
  rcases le_total M (r 3 N) with le | le
  · have hAn : A.card ≤ N := by simpa using card_le_card hA
    have hAr : A.card ≤ 22*r 3 N := by omega
    calc
      A.card^3 = A.card * A.card^2 := by ring
      _ ≤ N * (22*r 3 N)^2 := by gcongr
      _ ≤ 22^3*(K+1)*N*(r 3 N)^2 := by
        nlinarith only [Nat.zero_le (K*N*(r 3 N)^2), Nat.zero_le (N*(r 3 N)^2)]
  · have hAr : A.card ≤ 22*M := by omega
    calc
      A.card^3 ≤ (22*M)^3 := by gcongr
      _ = 22^3*M^3 := by ring
      _ ≤ 22^3*(K*N*(r 3 N)^2) := by gcongr
      _ ≤ 22^3*(K+1)*N*(r 3 N)^2 := by
        nlinarith only [Nat.zero_le (N*(r 3 N)^2)]

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R2
