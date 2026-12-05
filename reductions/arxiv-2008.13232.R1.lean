import OMAStatements.S_arxiv_2008_13232

/-!
For a composition with two terminal parts, increasing the two terminal parts
together leaves its interior composition fixed. This reduction uses induction
along these families. The seven-segment family in H1 is singled out because
the two-vertex extension there admits an explicit symmetric chain construction.
-/
open OMA.S_arxiv_2008_13232
namespace OMA.R_arxiv_2008_13232_R1

/-- Equal terminal arms around five unit segments. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → HasCenteredChains [k,1,1,1,1,1,k]

/-- Starting fences have one segment or a unit terminal segment. -/
def H2 : Prop := ∀ α : List ℕ, α ≠ [] → (∀ a ∈ α, 0 < a) →
  (∀ k : ℕ, 1 ≤ k → α ≠ [k,1,1,1,1,1,k]) →
  (∀ (a : ℕ) (mid : List ℕ) (b : ℕ), α = a :: (mid ++ [b]) → a = 1 ∨ b = 1) →
  HasCenteredChains α

/-- Extend both terminal segments by one with the interior fixed. -/
def H3 : Prop := ∀ (a : ℕ) (mid : List ℕ) (b : ℕ), 0 < a → 0 < b →
  (∀ t ∈ mid, 0 < t) →
  (∀ k : ℕ, 1 ≤ k → (a+1) :: (mid ++ [b+1]) ≠ [k,1,1,1,1,1,k]) →
  HasCenteredChains (a :: (mid ++ [b])) → HasCenteredChains ((a+1) :: (mid ++ [b+1]))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2008_13232.main := by
  classical
  intro family base extend α nonempty positive
  suffices solve : ∀ n : ℕ, ∀ β : List ℕ, β.sum = n → β ≠ [] →
      (∀ x ∈ β, 0 < x) → HasCenteredChains β by
    exact solve _ α rfl nonempty positive
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β order present pos
    by_cases special : ∃ k : ℕ, 1 ≤ k ∧ β = [k,1,1,1,1,1,k]
    · obtain ⟨k,hk,rfl⟩ := special
      exact family k hk
    have other : ∀ k : ℕ, 1 ≤ k → β ≠ [k,1,1,1,1,1,k] :=
      fun k hk e => special ⟨k,hk,e⟩
    by_cases start : ∀ (a : ℕ) (mid : List ℕ) (b : ℕ),
        β = a :: (mid ++ [b]) → a = 1 ∨ b = 1
    · exact base β present pos other start
    push Not at start
    obtain ⟨a,mid,b,rfl,ha,hb⟩ := start
    have ap := pos a (by simp)
    have bp := pos b (by simp)
    have mp : ∀ t ∈ mid, 0 < t := fun t ht => pos t (by simp [ht])
    have aa : a-1+1=a := by omega
    have bb : b-1+1=b := by omega
    let γ := (a-1)::(mid++[b-1])
    have small : γ.sum < n := by
      simp [γ,List.sum_append] at order ⊢
      omega
    have prev := ih _ small γ rfl (by simp [γ]) (by
      intro t ht
      simp [γ] at ht
      rcases ht with h | h | h
      · omega
      · exact mp t h
      · omega)
    have result := extend (a-1) mid (b-1) (by omega) (by omega) mp
      (by simpa only [aa,bb] using other) prev
    simpa only [aa,bb] using result

end OMA.R_arxiv_2008_13232_R1
