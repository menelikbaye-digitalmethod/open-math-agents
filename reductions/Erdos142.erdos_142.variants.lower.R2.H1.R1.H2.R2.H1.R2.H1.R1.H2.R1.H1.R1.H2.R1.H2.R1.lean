import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1

/-! Long three-term progressions can be tested by a dyadic sieve and by
rounding on each residue class to separated short intervals. The resulting
transversal controls disjoint packings. -/

open Finset

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-- Rounding inside separated cells sends a surviving long progression to a
nonconstant progression of cell indices. -/
def H1 : Prop :=
  let ShortBlocks (N : ℕ) (A : Finset ℕ) (m : ℕ) : Prop :=
    ∃ (w h : ℕ → ℕ) (Z : ℕ → Finset ℕ) (C : Finset ℕ), C ⊆ A ∧
      (∀ r, (w r)^2 ≤ N) ∧
      (∀ r a d : ℕ, 0 < d → a ∈ Z r → a+d ∈ Z r → a+2*d ∈ Z r → False) ∧
      (∀ x ∈ C, let r := x % (4^m)
        (x+h r) % (2*w r) < w r ∧ (x+h r) / (2*w r) ∈ Z r) ∧
      12*(A \ C).card ≤ A.card
  let Transversal (N : ℕ) (A : Finset ℕ) (m : ℕ) : Prop :=
    ∃ B ⊆ A, 12*B.card ≤ A.card ∧
      ∀ a d : ℕ, N < d^2 → 4^m ∣ d → ({a, a+d, a+2*d} : Finset ℕ) ⊆ A →
        ∃ x ∈ ({a, a+d, a+2*d} : Finset ℕ), x ∈ B
  ∀ N A m, ShortBlocks N A m → Transversal N A m

/-- The m strides 2, 8, ..., 2·4^(m−1) force a missed difference into 4^m ℕ.
Disjointness charges each surviving triple to a distinct transversal point. -/
def H2 : Prop :=
  let Transversal (N : ℕ) (A : Finset ℕ) (m : ℕ) : Prop :=
    ∃ B ⊆ A, 12*B.card ≤ A.card ∧
      ∀ a d : ℕ, N < d^2 → 4^m ∣ d → ({a, a+d, a+2*d} : Finset ℕ) ⊆ A →
        ∃ x ∈ ({a, a+d, a+2*d} : Finset ℕ), x ∈ B
  let Packing (N : ℕ) (A : Finset ℕ) {m : ℕ} (s : Fin m → ℕ) : Prop :=
    ∀ P : Finset (Finset ℕ), (∀ X ∈ P, X ⊆ A ∧ ∃ a d : ℕ, 0 < d ∧ N < d^2 ∧
      X = {a,a+d,a+2*d} ∧ ∀ i t, d ≠ (2*t+1)*s i ∧ 2*d ≠ (2*t+1)*s i) →
      (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y) →
      4*(P.biUnion id).card ≤ A.card
  ∀ N A m, Transversal N A m → Packing N A (fun i : Fin m => 2*4^i.val)

/-- Remaining configurations are dispersed for every affordable short-block
representation. The stride search uses only powers of two. -/
def H3 : Prop :=
  let ShortBlocks (N : ℕ) (A : Finset ℕ) (m : ℕ) : Prop :=
    ∃ (w h : ℕ → ℕ) (Z : ℕ → Finset ℕ) (C : Finset ℕ), C ⊆ A ∧
      (∀ r, (w r)^2 ≤ N) ∧
      (∀ r a d : ℕ, 0 < d → a ∈ Z r → a+d ∈ Z r → a+2*d ∈ Z r → False) ∧
      (∀ x ∈ C, let r := x % (4^m)
        (x+h r) % (2*w r) < w r ∧ (x+h r) / (2*w r) ∈ Z r) ∧
      12*(A \ C).card ≤ A.card
  let Packing (N : ℕ) (A : Finset ℕ) {m : ℕ} (s : Fin m → ℕ) : Prop :=
    ∀ P : Finset (Finset ℕ), (∀ X ∈ P, X ⊆ A ∧ ∃ a d : ℕ, 0 < d ∧ N < d^2 ∧
      X = {a,a+d,a+2*d} ∧ ∀ i t, d ≠ (2*t+1)*s i ∧ 2*d ≠ (2*t+1)*s i) →
      (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y) →
      4*(P.biUnion id).card ≤ A.card
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ≤ N*A.card → N^3 < A.card^4 →
    (∀ m, 16^m*A.card ≤ K*N → ¬ ShortBlocks N A m) →
    ∃ m : ℕ, 16^m*A.card ≤ K*N ∧ ∃ e : Fin m → ℕ, Packing N A (fun i => 2^(e i))

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  let ShortBlocks (N : ℕ) (A : Finset ℕ) (m : ℕ) : Prop :=
    ∃ (w h : ℕ → ℕ) (Z : ℕ → Finset ℕ) (C : Finset ℕ), C ⊆ A ∧
      (∀ r, (w r)^2 ≤ N) ∧
      (∀ r a d : ℕ, 0 < d → a ∈ Z r → a+d ∈ Z r → a+2*d ∈ Z r → False) ∧
      (∀ x ∈ C, let r := x % (4^m)
        (x+h r) % (2*w r) < w r ∧ (x+h r) / (2*w r) ∈ Z r) ∧
      12*(A \ C).card ≤ A.card
  rintro blocks pack ⟨K, difficult⟩
  refine ⟨K, ?_⟩
  intro N A hN sub free dense many small big
  by_cases found : ∃ m, 16^m*A.card ≤ K*N ∧ ShortBlocks N A m
  · obtain ⟨m, budget, chart⟩ := found
    exact ⟨m,budget,fun i => 2*4^i.val,fun _ => by positivity,pack N A m (blocks N A m chart)⟩
  · obtain ⟨m,budget,e,bound⟩ := difficult N A hN sub free dense many small big
      (fun m hm hc => found ⟨m, hm, hc⟩)
    exact ⟨m,budget,fun i => 2^(e i),fun _ => by positivity,bound⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
