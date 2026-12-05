import OMAStatements.S_oeis_a401737
/-!
# Explicit infinite progressions for the diagonal of the greedy square coloring

The array and conjecture are due to Alper Ferudun. The finite-window propagation,
packed mex certificate and its verification adapt @masmt555's LeftToSolve PR
128309. @DevinWatson established the basic greedy symmetry and diagonal witness
lemmas in PR 117273. Here the new simultaneous diagonal/row matching test
turns certified row phases into infinite lower bounds on the diagonal itself.
-/
namespace OMA.R_oeis_a401737_R1
open OMA.S_oeis_a401737

private def IsT (T : ℕ → ℕ → ℕ) : Prop := ∀ x y, T x y = sInf {c : ℕ | ¬∃ d : ℕ, 1≤d ∧ d ≤ min x y ∧ T (x-d) y = c ∧ T x (y-d) = c ∧ T (x-d) (y-d) = c}

private theorem as_mex {T : ℕ → ℕ → ℕ} (h : Good T) : IsT T := by
  intro x y
  have e := (h x y).csInf_eq
  simpa only [le_min_iff,and_assoc] using e.symm

private theorem symmetric {T : ℕ → ℕ → ℕ} (h : IsT T) (x y : ℕ) : T x y=T y x := by
  induction n : x+y using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    rw [h x y,h y x]
    congr 1
    ext c
    simp only [Set.mem_ofPred_eq]
    apply not_congr
    constructor <;> rintro ⟨d,hd,hm,p,q,r⟩
    · have dx := hm.trans (min_le_left _ _)
      have dy := hm.trans (min_le_right _ _)
      refine ⟨d,hd,by simpa [min_comm] using hm,?_,?_,?_⟩
      · rw [ih _ (by omega) (y-d) x rfl]; exact q
      · rw [ih _ (by omega) y (x-d) rfl]; exact p
      · rw [ih _ (by omega) (y-d) (x-d) rfl]; exact r
    · have dy := hm.trans (min_le_left _ _)
      have dx := hm.trans (min_le_right _ _)
      refine ⟨d,hd,by simpa [min_comm] using hm,?_,?_,?_⟩
      · rw [ih _ (by omega) (x-d) y rfl]; exact q
      · rw [ih _ (by omega) x (y-d) rfl]; exact p
      · rw [ih _ (by omega) (x-d) (y-d) rfl]; exact r

/-- Every lower color has an earlier matching diagonal/row witness, and simultaneous
witnesses for all smaller colors force the diagonal to reach the indicated threshold. -/
theorem matching_iff {T : ℕ → ℕ → ℕ} (h : Good T) (n k : ℕ) :
    k ≤ T n n ↔ ∀ c<k, ∃ y<n, T y y=c ∧ T n y=c := by
  constructor
  · intro hk c hc
    by_contra bad
    have legal : c ∈ {v : ℕ | ¬∃ d : ℕ, 1≤d ∧ d≤n ∧ d≤n ∧ T (n-d) n=v ∧ T n (n-d)=v ∧ T (n-d) (n-d)=v} := by
      rintro ⟨d,hd,dn,_,_,e,f⟩
      exact bad ⟨n-d,by omega,f,e⟩
    have := (h n n).2 legal
    omega
  · intro hall
    by_contra! bad
    obtain ⟨y,hy,diag,row⟩ := hall _ bad
    have legal := (h n n).1
    apply legal
    refine ⟨n-y,by omega,by omega,by omega,?_⟩
    rw [show n-(n-y)=y by omega]
    exact ⟨(symmetric (as_mex h) y n).trans row,row,diag⟩

/-- Every column in either progression forces at least seven diagonal colors. -/
def H1 : Prop := ∀ T : ℕ → ℕ → ℕ, Good T → ∀ n : ℕ, 110≤n → (n%32=29 ∨ n%32=30) → 7≤T n n

/-- For each higher threshold, find a single column in either certified progression
whose earlier diagonal and row entries match in each remaining color. -/
def H2 : Prop := ∀ T : ℕ → ℕ → ℕ, Good T → ∀ k : ℕ, 7≤k → ∃ n : ℕ, 110≤n ∧
    (n%32=29 ∨ n%32=30) ∧ ∀ c : ℕ, 7≤c → c≤k → ∃ y<n, T y y=c ∧ T n y=c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401737.main := by
  intro base cover T h k
  obtain ⟨n,hn,hr,hi⟩ := cover T h (max k 7) (le_max_right _ _)
  have big : k+1 ≤ T n n := by
    apply (matching_iff h n (k+1)).mpr
    intro c hc
    by_cases lo : c<7
    · exact (matching_iff h n 7).mp (base T h n hn hr) c lo
    · exact hi c (by omega) (le_trans (by omega : c ≤ k) (le_max_left _ _))
  obtain ⟨j,hj,diag,_⟩ := (matching_iff h n (k+1)).mp big k (by omega)
  exact ⟨j,diag⟩

end OMA.R_oeis_a401737_R1
