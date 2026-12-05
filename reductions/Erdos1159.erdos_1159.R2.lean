import FormalConjectures.ErdosProblems.«1159»

-- Reduction of Erdős Problem 1159
-- Credit: @ashwal

/-! Approximate blocking with any fixed power saving suffices in arbitrary
finite projective planes. The repair specializes the forbidden-colouring
framework of Wanless and Wood, Theorem 3, DOI 10.1137/21M1421015. -/
namespace OMA.R_Erdos1159_erdos_1159_R2
open Configuration Finset
open scoped Classical

/-- Uniformly bounded loads, with at most O(q^(s/(s+1))) missed lines
for some absolute integer s. Only sufficiently large orders matter. -/
def H1 : Prop :=
  ∃ K s A N : ℕ, ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L],
    N ≤ ProjectivePlane.order P L → ∃ X : Finset P, (∀ l : L, (X.filter (·∈l)).card ≤ K) ∧
      (univ.filter (fun l : L => (X.filter (·∈l)).card = 0)).card^(s+1) ≤
        A*(ProjectivePlane.order P L)^s

/-- A private transversal repairs any prescribed family of holes at this rate.
Its cap depends only on the exponent, and the threshold absorbs the leading constant. -/
def H2 : Prop :=
  ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
    (s A : ℕ) (H : Finset L), 4^(2*s+2)*A^2 ≤ ProjectivePlane.order P L →
    H.card^(s+1) ≤ A*(ProjectivePlane.order P L)^s →
    ∃ B : Finset P, B.card=H.card ∧ (∀ l∈H, (B.filter (·∈l)).card=1) ∧
      ∀ l : L, (B.filter (·∈l)).card ≤ 2*s+2

theorem main : H1 → H2 → type_of% @Erdos1159.erdos_1159 := by
  classical
  intro approx repair
  obtain ⟨K,s,A,N,find⟩ := approx
  let M := max N (4^(2*s+2)*A^2)
  refine ⟨max M (K+(2*s+2)),by omega,?_⟩
  intro P L _ _ _ _
  let q := ProjectivePlane.order P L
  by_cases large : M ≤ q
  · obtain ⟨X,upper,small⟩ := find P L ((le_max_left ..).trans large)
    obtain ⟨B,_,hit,cap⟩ := repair P L s A (univ.filter (fun l : L => (X.filter (fun x => x ∈ l)).card = 0))
      ((le_max_right ..).trans large) small
    refine ⟨↑(X ∪ B),?_⟩
    intro l
    have id : ((↑(X ∪ B) : Set P) ∩ {p : P | p ∈ l}) = (↑((X.filter (fun x => x ∈ l)) ∪ (B.filter (fun x => x ∈ l))) : Set P) := by
      ext p; simp [or_and_right]
    rw [id,Set.ncard_coe_finset]
    refine ⟨?_,((card_union_le ..).trans (Nat.add_le_add (upper l) (cap l))).trans (le_max_right ..)⟩
    by_cases zero : ((X.filter (fun x => x ∈ l))).card=0
    · have h := hit l (mem_filter.mpr ⟨mem_univ _,zero⟩)
      exact h.ge.trans (card_le_card subset_union_right)
    · exact (Nat.pos_of_ne_zero zero).trans_le (card_le_card subset_union_left)
  · refine ⟨Set.univ,fun l => ?_⟩
    have line : ({p : P | p ∈ l} : Set P).ncard = q+1 := by
      exact ProjectivePlane.pointCount_eq (P:=P) l
    rw [Set.univ_inter,line]
    omega

end OMA.R_Erdos1159_erdos_1159_R2
