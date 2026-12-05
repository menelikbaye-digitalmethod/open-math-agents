import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2

/-!
Reduce the finite density test to a uniform bound on the number of allowed
remainders in an exact additive basis formed from a quotient and a remainder.
The quotient set and the modulus may vary. The bound depends only on the
ordered representation cap. The first step is the two-carry construction.
The second step is the open factor-size bound.

The compactness and prefix comparison lemmas are from @anmolspace's
Erdős 28 density reduction in PR 6953, building on @TheWaler's PR 4711.
Research handoff by @Medrov with OpenAI Codex.
-/

namespace OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1

open Finset AdditiveCombinatorics
open scoped Classical

/-- In base m, restricting both digits to an exact cap-g basis gives
another exact basis. There are at most two carries, each costing g². -/
def H1 : Prop := ∀ (A : Set ℕ) (g m : ℕ), 0 < m →
    (∀ n, ∃ a∈A, ∃ b∈A, a+b=n) → (∀ n, sumRep A n ≤ g) →
    let T : Set ℕ := {x | x%m∈A ∧ x/m∈A}
    (∀ n, ∃ a∈T, ∃ b∈T, a+b=n) ∧ ∀ n, sumRep T n ≤ 2*g^2

/-- For a fixed cap G, bound the number of allowed remainders in an
exact basis whose membership separates into a quotient and a remainder. -/
def H2 : Prop := ∀ G : ℕ, ∃ C : ℕ, ∀ (m : ℕ) (F : Finset ℕ) (B : Set ℕ),
    0 < m → F ⊆ range m →
    let T : Set ℕ := {x | x%m∈F ∧ x/m∈B}
    (∀ n, ∃ a∈T, ∃ b∈T, a+b=n) → (∀ n, sumRep T n ≤ G) → F.card ≤ C

private theorem prefix_size (A : Set ℕ) (m : ℕ)
    (cover : ∀ n, ∃ a∈A, ∃ b∈A, a+b=n) :
    m ≤ ((range m).filter (·∈A)).card^2 := by
  classical
  let F := (range m).filter (·∈A)
  have inc : range m ⊆ (F ×ˢ F).image (fun p => p.1+p.2) := by
    intro n hn
    have small := mem_range.mp hn
    obtain ⟨a,ha,b,hb,eq⟩ := cover n
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega),hb⟩⟩,eq⟩
  simpa only [card_range,card_product,sq,F] using (card_le_card inc).trans card_image_le

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R1_H1_R2.H2 := by
  classical
  intro lift limited g K
  have block : ∃ M : ℕ, ∀ S : Finset ℕ, S ⊆ Iic M →
      (∀ n≤M, ∃ a∈S, ∃ b∈S, a+b=n) → ∃ n≤M, g < sumRep (S:Set ℕ) n := by
    by_contra none
    obtain ⟨A,cover,cap⟩ := OMA.Erdos28DensityTransfer.infinite_counterexample g none
    obtain ⟨C,bound⟩ := limited (2*g^2)
    let m := (C+1)^2
    have pos : 0 < m := pow_pos (Nat.succ_pos _) _
    let F := (range m).filter (·∈A)
    have same : {x : ℕ | x%m∈F ∧ x/m∈A} = {x : ℕ | x%m∈A ∧ x/m∈A} := by
      ext x
      simp [F, Nat.mod_lt _ pos]
    obtain ⟨covers,counts⟩ := lift A g m pos cover cap
    have test := bound m F A pos (filter_subset ..)
    change (∀ n, ∃ a∈{x : ℕ | x%m∈F ∧ x/m∈A}, ∃ b∈{x : ℕ | x%m∈F ∧ x/m∈A}, a+b=n) →
      (∀ n, sumRep {x : ℕ | x%m∈F ∧ x/m∈A} n ≤ 2*g^2) → F.card ≤ C at test
    rw [same] at test
    have upper := Nat.pow_le_pow_left (test covers counts) 2
    have lower : (C+1)^2 ≤ F.card^2 := prefix_size A m cover
    nlinarith only [upper,lower,Nat.zero_le C]
  obtain ⟨M,stop⟩ := block
  refine ⟨max K M,le_max_left ..,?_⟩
  intro S _ cover _
  let U := S ∩ Iic M
  have agree {a : ℕ} (ha : a≤M) : a∈U ↔ a∈S := by simp [U,ha]
  have covers (n : ℕ) (hn : n≤M) : ∃ a∈U, ∃ b∈U, a+b=n := by
    obtain ⟨a,ha,b,hb,eq⟩ := cover n (hn.trans (le_max_right ..))
    exact ⟨a,(agree (by omega)).mpr ha,b,(agree (by omega)).mpr hb,eq⟩
  obtain ⟨n,hn,large⟩ := stop U inter_subset_right covers
  have eq := OMA.Erdos28DensityTransfer.count_prefix (U:Set ℕ) (S:Set ℕ) n
    (fun x hx => agree (hx.trans hn))
  exact ⟨n,hn.trans (le_max_right ..),eq ▸ large⟩

end OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1
