import OMAStatements.S_oeis_a397790

/-! Reduce the two global nearest-prime comparisons to integer tests on the
two primes bracketing the square root. The open-interval exclusion is Jianing
Song's formulation in A397789. The endpoint asks about a tie of prime squares. -/
namespace OMA.R_oeis_a397790_R1

private theorem bracket (N : ℕ) (hN : 4 ≤ N) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a^2 ≤ N ∧ N < b^2 ∧ a < b ∧
      ∀ s : ℕ, s.Prime → s ≤ a ∨ b ≤ s := by
  let lower := (Finset.range (N+1)).filter fun p => p.Prime ∧ p^2 ≤ N
  have two : 2 ∈ lower := by simp [lower, Nat.prime_two]; omega
  let a := lower.max' ⟨2,two⟩
  have ha := Finset.mem_filter.mp (lower.max'_mem ⟨2,two⟩)
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (N+1)
  have hex : ∃ p : ℕ, p.Prime ∧ N < p^2 :=
    ⟨p,hp',by have := Nat.le_self_pow (by decide : 2 ≠ 0) p; omega⟩
  let b := Nat.find hex
  obtain ⟨hb,hbN⟩ := Nat.find_spec hex
  refine ⟨a,b,ha.2.1,hb,ha.2.2,hbN,?_,?_⟩
  · by_contra! h
    have := Nat.pow_le_pow_left h 2
    change N < b^2 at hbN
    have hl : a^2 ≤ N := ha.2.2
    omega
  · intro s hs
    by_cases h : s^2 ≤ N
    · exact Or.inl (lower.le_max' s (by
        simp only [lower, Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := Nat.le_self_pow (by decide : 2 ≠ 0) s; omega, hs,h⟩))
    · exact Or.inr (Nat.find_min' hex ⟨hs,by omega⟩)

/-- Exclude the open interval between the two ways of taking the midpoint. -/
def H1 : Prop := ∀ a b q : ℕ, a.Prime → b.Prime → q.Prime → a < b →
    (∀ s : ℕ, s.Prime → s ≤ a ∨ b ≤ s) →
    ¬ ((a+b)^2 < 4*q^3 ∧ 2*q^3 < a^2+b^2)

/-- Exclude the upper endpoint, at which the two prime squares tie. -/
def H2 : Prop := ∀ a b q : ℕ, a.Prime → b.Prime → q.Prime → a < b →
    (∀ s : ℕ, s.Prime → s ≤ a ∨ b ≤ s) → 2*q^3 ≠ a^2+b^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397790.main := by
  intro hgap htie q hq
  let N := q^3
  have hN : 4 ≤ N := by dsimp [N]; have := hq.two_le; nlinarith [Nat.pow_le_pow_left hq.two_le 3]
  obtain ⟨a,b,ha,hb,hal,hbr,hab,adj⟩ := bracket N hN
  have tie := htie a b q ha hb hq hab adj
  change 2*N ≠ a^2+b^2 at tie
  let x := Real.sqrt (N : ℝ)
  have hx : x^2=(N : ℝ) := Real.sq_sqrt (by positivity)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have ax : (a : ℝ) ≤ x := by
    have hr : (a : ℝ)^2 ≤ (N : ℝ) := by exact_mod_cast hal
    nlinarith
  have xb : x ≤ (b : ℝ) := by
    have hr : (N : ℝ) < (b : ℝ)^2 := by exact_mod_cast hbr
    nlinarith
  change ∃ r : ℕ, r.Prime ∧ (∀ s : ℕ, s.Prime → s ≠ r → Nat.dist (r^2) N < Nat.dist (s^2) N) ∧ _
  have castX : Real.sqrt ((q : ℝ)^3) = x := by simp [x,N]
  by_cases lo : 2*N < a^2+b^2
  · have mid : 4*N ≤ (a+b)^2 := by
      have h := hgap a b q ha hb hq hab adj
      change ¬ ((a+b)^2 < 4*N ∧ 2*N < a^2+b^2) at h
      omega
    have midR : 4*(N : ℝ) ≤ ((a : ℝ)+b)^2 := by exact_mod_cast mid
    have leftCloser : 2*x ≤ (a : ℝ)+b := by nlinarith [sq_nonneg (2*x-((a : ℝ)+b))]
    refine ⟨a,ha,?_,?_⟩
    · intro s hs hne
      rcases adj s hs with hl | hr
      · have hlt := Nat.pow_lt_pow_left (lt_of_le_of_ne hl hne) (by decide : 2≠0)
        unfold Nat.dist; omega
      · have hle := Nat.pow_le_pow_left hr 2
        unfold Nat.dist; omega
    · intro s hs
      rw [castX,abs_of_nonpos (sub_nonpos.mpr ax)]
      rcases adj s hs with hl | hr
      · have h : (s : ℝ) ≤ a := by exact_mod_cast hl
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h : (b : ℝ) ≤ s := by exact_mod_cast hr
        rw [abs_of_nonneg (by linarith)]; linarith
  · have hi : a^2+b^2 < 2*N := by omega
    have hiR : (a : ℝ)^2+(b : ℝ)^2 < 2*N := by exact_mod_cast hi
    have rightCloser : (a : ℝ)+b ≤ 2*x := by
      nlinarith [sq_nonneg ((a : ℝ)-b), sq_nonneg ((a : ℝ)+b-2*x)]
    refine ⟨b,hb,?_,?_⟩
    · intro s hs hne
      rcases adj s hs with hl | hr
      · have hle := Nat.pow_le_pow_left hl 2
        unfold Nat.dist; omega
      · have hlt := Nat.pow_lt_pow_left (lt_of_le_of_ne hr hne.symm) (by decide : 2≠0)
        unfold Nat.dist; omega
    · intro s hs
      rw [castX,abs_of_nonneg (sub_nonneg.mpr xb)]
      rcases adj s hs with hl | hr
      · have h : (s : ℝ) ≤ a := by exact_mod_cast hl
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h : (b : ℝ) ≤ s := by exact_mod_cast hr
        rw [abs_of_nonneg (by linarith)]; linarith

end OMA.R_oeis_a397790_R1
