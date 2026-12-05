import OMAReductions.R_OeisA234809_conjecture_R1

/-!
Zhi-Wei Sun's cototient problem, above the range in upstream PR 64801.
Use t = n-k and d = t-φ(t). For distinct primes r,s, the offset at t=rs is
r+s-1. At odd inputs t=2r gives even offset r+1. The exceptional small
choices t=2 and t=4 give offsets 1 and 2 respectively.
-/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R1

open OeisA234809

/-- For even inputs, seek an odd offset from two distinct odd primes, or offset one. -/
def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → Even n → (n-1).Prime ∨
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < r ∧ r < s ∧ r*s < n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime

/-- For odd inputs, seek offset two or an offset one larger than an odd prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → ¬ Even n → (n-2).Prime ∨
    ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime

private theorem semiprimeOffset {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s) :
    r*s - (r*s).totient = r+s-1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hr hs).mpr ne), Nat.totient_prime hr, Nat.totient_prime hs]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne_zero
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne_zero
  simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
  omega

private theorem witness {n t d : ℕ} (ht : 0 < t) (small : t < n)
    (offset : t - t.totient = d) (hp : (n-d).Prime) (hq : (2*d+1).Prime) : 0 < a n := by
  have le := Nat.totient_le t
  have back : n - (n - t) = t := by omega
  have translate : n-t + t.totient = n-d := by omega
  have recover : n - (n-d) = d := by omega
  unfold a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨n-t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  simp [back, translate, recover, hp, hq]

theorem main : H1 → H2 → OMA.R_OeisA234809_conjecture_R1.H2 := by
  intro evenCase oddCase n hn
  by_cases parity : Even n
  · rcases evenCase n hn parity with hp | ⟨r, s, hr, hs, _, lt, small, hp, hq⟩
    · exact witness (t := 2) (d := 1) (by decide) (by omega) (by decide) hp (by decide)
    · exact witness (Nat.mul_pos hr.pos hs.pos) small (semiprimeOffset hr hs (by omega)) hp hq
  · rcases oddCase n hn parity with hp | ⟨r, hr, gt, small, hp, hq⟩
    · exact witness (t := 4) (d := 2) (by decide) (by omega) (by decide) hp (by decide)
    · have off := semiprimeOffset Nat.prime_two hr (by omega)
      have off' : 2*r - (2*r).totient = r+1 := by omega
      exact witness (Nat.mul_pos (by decide : 0 < 2) hr.pos) small off' hp hq

end OMA.R_OeisA234809_conjecture_R1_H2_R1
