import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2
import Mathlib

/-! For each positive gap, square the number of its three-term progressions.
The reflection bound can use the sumset size and collision count on any subsupport.
In the high-collision branch the remaining structural input asks for a subsupport
with sufficient size relative to its ordered midpoint count. The finite analytic
estimate uses the logarithmic gain in Proposition 6.7 of Pohoata and Roche-Newton.
The one-shell realization is due to @chrisneeley, following @MechaNuggan.
The fixed-size alteration for the reflection argument is from the parent reduction. -/
-- uses note #198895
-- uses note #199419
-- uses note #219941

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R4

open Finset Real

/-- Structural input only in the remaining range where every subsupport exceeds the reflection bound. A single subsupport may
retain a tradeoff between its size and its ordered midpoint count. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N → N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ≤ N*A.card →
    (∀ U ⊆ A, U.Nonempty → 2*N*U.card^6 <
      A.card^3*((U ×ˢ U).image (fun p => p.1+p.2)).card^2*
        (U.card^2+(∑ d ∈ Icc 1 N, (U.filter (fun a => a+d∈U ∧ a+2*d∈U)).card^2))) →
    ∃ D ⊆ A, D.Nonempty ∧
      let T := ((D ×ˢ D).filter (fun p => ∃ y ∈ D, p.1+p.2=2*y)).card
      let L := logb 2 (max (2:ℝ) ((T:ℝ)/D.card))
      (A.card:ℝ)^3*(2:ℝ)^(4*sqrt (2*L)) ≤ (K:ℝ)*N*D.card^2*sqrt L

/-- The sumset size and gap-collision energy together give an independent set. Reflection fibers
with a common sum contain precisely the same-gap pairs counted by the energy. -/
def H2 : Prop :=
  ∀ (N : ℕ) (A U : Finset ℕ), U ⊆ A → U.Nonempty → A ⊆ Icc 1 N →
    A.card^3*((U ×ˢ U).image (fun p => p.1+p.2)).card^2*
      (U.card^2+(∑ d ∈ Icc 1 N, (U.filter (fun a => a+d∈U ∧ a+2*d∈U)).card^2)) ≤ 2*N*U.card^6 →
    ∃ B ⊆ A, B.Nonempty ∧ (∀ a d : ℕ, 0 < d → a∈B → a+d∈B → a+2*d∉B) ∧
      A.card^3 ≤ 128*N*B.card^2

/-- Finite incidence-sensitive extraction, including the logarithmic gain. -/
def H3 : Prop :=
  ∀ (K N : ℕ) (A D : Finset ℕ), D ⊆ A → D.Nonempty →
    (let T := ((D ×ˢ D).filter (fun p => ∃ y ∈ D, p.1+p.2=2*y)).card
     let L := logb 2 (max (2:ℝ) ((T:ℝ)/D.card))
     (A.card:ℝ)^3*(2:ℝ)^(4*sqrt (2*L)) ≤ (K:ℝ)*N*D.card^2*sqrt L) →
    ∃ B ⊆ A, B.Nonempty ∧ (∀ a d : ℕ, 0 < d → a∈B → a+d∈B → a+2*d∉B) ∧
      A.card^3 ≤ 1049600^2*K*N*B.card^2

lemma one_shell {A B : Finset ℕ} {N K : ℕ}
    (hBA : B ⊆ A) (hne : B.Nonempty) (hB : B ⊆ Finset.Icc 1 N)
    (hfree : ∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2*t ∉ B)
    (hsize : A.card^3 ≤ K*N*B.card^2) :
    ∃ C ⊆ A, C.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ×ℕ)),
      Set.InjOn φ (C : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈C → a+t∈C → a+2*t∈C →
        (¬∀ i, φ a i + φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3 * ((C.image (fun x => ∑ i, (φ x i)^2)).card)^2 * (C.card+E.card)
        ≤ K*N*C.card^3 := by
  let φ (x : ℕ) (i : Fin (N+1)) : ℤ := if i.val = x then 1 else 0
  have hlt : ∀ x ∈ B, x < N+1 := fun x hx => by
    have := (Finset.mem_Icc.mp (hB hx)).2
    omega
  have hinj : Set.InjOn φ (B : Set ℕ) := by
    intro x hx y _ he
    let j : Fin (N+1) := ⟨x, hlt x hx⟩
    have hej := congrFun he j
    by_contra hxy
    simp [φ, j, hxy] at hej
  have hnorm : ∀ x ∈ B, ∑ i, (φ x i)^2 = 1 := by
    intro x hx
    let j : Fin (N+1) := ⟨x, hlt x hx⟩
    have hj : ∀ i : Fin (N+1), i.val = x ↔ i = j := fun i =>
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [φ, hj, apply_ite (fun z : ℤ => z ^ 2)]
  have hcard : (B.image (fun x => ∑ i, (φ x i)^2)).card = 1 := by
    obtain ⟨x, hx⟩ := hne
    rw [show B.image (fun x => ∑ i, (φ x i)^2) = {1} by
      ext z
      constructor
      · rintro hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        simpa using hnorm y hy
      · intro hz
        obtain rfl : z = 1 := Finset.mem_singleton.mp hz
        exact Finset.mem_image.mpr ⟨x, hx, hnorm x hx⟩]
    simp
  refine ⟨B, hBA, hne, N+1, φ, ∅, hinj, ?_, ?_⟩
  · intro a t ht ha hb hc _
    exact (hfree a t ht ha hb hc).elim
  · rw [hcard]
    simp only [Finset.card_empty, add_zero, one_pow, mul_one]
    simpa [pow_succ, mul_assoc] using Nat.mul_le_mul_right B.card hsize

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H1 := by
  intro hstructure hcollision hextract
  obtain ⟨K,hK⟩ := hstructure
  let C := max 128 (1049600^2*K)
  refine ⟨C,?_⟩
  intro N A hp hA hf hw ht hs
  have hsubset : ∃ B ⊆ A, B.Nonempty ∧
      (∀ a d : ℕ, 0 < d → a∈B → a+d∈B → a+2*d∉B) ∧ A.card^3 ≤ C*N*B.card^2 := by
    by_cases hlow : ∃ U ⊆ A, U.Nonempty ∧ A.card^3*((U ×ˢ U).image (fun p => p.1+p.2)).card^2*
        (U.card^2+(∑ d ∈ Icc 1 N, (U.filter (fun a => a+d∈U ∧ a+2*d∈U)).card^2)) ≤ 2*N*U.card^6
    · obtain ⟨U,hUA,hu,hbudget⟩ := hlow
      obtain ⟨B,hBA,hne,hfree,hnum⟩ := hcollision N A U hUA hu hA hbudget
      have hmono := Nat.mul_le_mul_right (B.card^2) (Nat.mul_le_mul_right N (le_max_left 128 (1049600^2*K)))
      exact ⟨B,hBA,hne,hfree,hnum.trans hmono⟩
    · obtain ⟨D,hDA,hne,hcost⟩ := hK N A hp hA hf hw ht hs (fun U hUA hu => Nat.lt_of_not_ge (fun h => hlow ⟨U,hUA,hu,h⟩))
      obtain ⟨B,hBA,hB,hfree,hnum⟩ := hextract K N A D hDA hne hcost
      have hmono := Nat.mul_le_mul_right (B.card^2) (Nat.mul_le_mul_right N (le_max_right 128 (1049600^2*K)))
      exact ⟨B,hBA,hB,hfree,hnum.trans hmono⟩
  obtain ⟨B,hBA,hne,hfree,hnum⟩ := hsubset
  exact one_shell hBA hne (hBA.trans hA) hfree hnum

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R4
