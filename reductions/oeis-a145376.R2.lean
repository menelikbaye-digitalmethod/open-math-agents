import OMAStatements.S_oeis_a145376

/-! For the factor pair (P,2q) of (2Pq), the two inequalities describe
the window in which the associated triangular difference is the nearest one.
Inside this window the upper bound is downward closed in q. The lower
bound alone therefore determines the first admissible prime. -/

namespace OMA.R_oeis_a145376_R2
open OMA.S_oeis_a145376

private theorem least_window {G L U : ℕ → Prop}
    (witness : ∃ q : ℕ, q.Prime ∧ L q ∧ U q)
    (lower : ∀ q : ℕ, q.Prime → G q → L q)
    (inside : ∀ q : ℕ, q.Prime → L q → U q → G q) (upper : Antitone U) :
    sInf {q : ℕ | q.Prime ∧ G q} = sInf {q : ℕ | q.Prime ∧ L q} := by
  obtain ⟨w,pw,lw,uw⟩ := witness
  have eg : {q : ℕ | q.Prime ∧ G q}.Nonempty := ⟨w,pw,inside w pw lw uw⟩
  have el : {q : ℕ | q.Prime ∧ L q}.Nonempty := ⟨w,pw,lw⟩
  obtain ⟨pg,hg⟩ := Nat.sInf_mem eg
  obtain ⟨pl,hl⟩ := Nat.sInf_mem el
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨pl, inside _ pl hl (upper (Nat.sInf_le (show w ∈ {q : ℕ | q.Prime ∧ L q} from ⟨pw,lw⟩)) uw)⟩
  · exact Nat.sInf_le ⟨pg,lower _ pg hg⟩

/-- Prime existence in a short interval about half an odd prime. -/
def H1 : Prop := ∀ P : ℕ, P.Prime → 3 ≤ P → ∃ q : ℕ, q.Prime ∧
  (P - (2*q+2))^2 < 16*q+1 ∧ (2*q - (P+2))^2 < 8*P+1

/-- Every admissible prime is above the lower edge of the window. -/
def H2 : Prop := ∀ P q : ℕ, P.Prime → 3 ≤ P → q.Prime →
  IsTriangular (triCeil (q*P) - q*P) → (P - (2*q+2))^2 < 16*q+1

/-- The factor pair gives an admissible triangular difference throughout the window. -/
def H3 : Prop := ∀ P q : ℕ, P.Prime → 3 ≤ P → q.Prime →
  (P - (2*q+2))^2 < 16*q+1 → (2*q - (P+2))^2 < 8*P+1 →
  IsTriangular (triCeil (q*P) - q*P)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a145376.main := by
  intro h1 h2 h3 n hn
  have mono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  have formula (i : ℕ) (hi : 2 ≤ i) :
      a i = sInf {q : ℕ | q.Prime ∧ (p i - (2*q+2))^2 < 16*q+1} := by
    have hp : (p i).Prime := Nat.prime_nth_prime _
    have h3p : 3 ≤ p i := by
      rw [← Nat.nth_prime_one_eq_three]
      exact mono (show 1 ≤ i-1 by omega)
    apply least_window (h1 _ hp h3p) (h2 _ · hp h3p) (h3 _ · hp h3p)
    intro x y hxy hy
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hxy) _) _) hy
  rw [formula n hn, formula (n+1) (by omega)]
  have hpp : p n ≤ p (n+1) := mono (show n-1 ≤ n+1-1 by omega)
  have hh : 3 ≤ p (n+1) := by
    rw [← Nat.nth_prime_one_eq_three]
    exact mono (show 1 ≤ n+1-1 by omega)
  obtain ⟨q,pq,lq,_⟩ := h1 _ (Nat.prime_nth_prime _) hh
  obtain ⟨prime,lb⟩ := Nat.sInf_mem (show {q : ℕ | q.Prime ∧
    (p (n+1) - (2*q+2))^2 < 16*q+1}.Nonempty from ⟨q,pq,lq⟩)
  apply Nat.sInf_le
  exact ⟨prime, lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sub_le_sub_right hpp _) _) lb⟩

end OMA.R_oeis_a145376_R2
