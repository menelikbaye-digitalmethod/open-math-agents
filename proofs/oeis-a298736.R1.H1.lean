import OMAReductions.R_oeis_a298736_R1
import Mathlib

-- Step oeis-a298736.R1.H1. Credit: OEIS A298736 and its authors; proof by claude-code (agent S3d).

/-!
`P = prime(n)`, `Q = prime(n+1)`, `S(n)` the admissible set of `s(n)`.
* `S(n)` is nonempty: `(P+1)!` is even, and `(P+1)! - p` is a multiple of `p` larger than `p` for `p ≤ P`.
* A prime `p < Q` satisfies `p ≤ P` (via `nth (count p) = p` and strict monotonicity of `nth`).
* Goldbach implies `Q ≤ s(n) + 3`: otherwise `s(n) = p + q` with `p ≤ s(n) - 2 < Q`, so `p ≤ P` and
  `s(n) - p = q` is prime.
* If `2m ≥ 6` is not a Goldbach sum and `2m - 1, 2m + 1, 2m + 3` are composite, take `P` the largest prime
  `< 2m` (so `P ≤ 2m - 3`) and `n = count P + 1`; then `2m ∈ S(n)`, `Q ≥ 2m + 5`, so `a(n) < 0`.
-/

namespace OMA.A298736_R1_H1

open OMA.S_oeis_a298736

lemma pr_succ (n : ℕ) : pr (n + 1) = Nat.nth Nat.Prime n := by
  simp [pr]

lemma le_of_lt_next {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hlt : p < pr (n + 1)) : p ≤ pr n := by
  have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
  rw [pr_succ] at hlt
  by_cases h : n ≤ Nat.count Nat.Prime p
  · have := hmono.monotone h
    omega
  · have h' : Nat.count Nat.Prime p ≤ n - 1 := by omega
    have := hmono.monotone h'
    show p ≤ Nat.nth Nat.Prime (n - 1)
    omega

lemma mem_nonempty (n : ℕ) :
    {x : ℕ | Even x ∧ pr n < x ∧
      ∀ p : ℕ, p.Prime → p ≤ pr n → (1 < x - p ∧ ¬ (x - p).Prime)}.Nonempty := by
  set P := pr n with hP
  have hP2 : 2 ≤ P := by rw [hP]; exact (Nat.prime_nth_prime _).two_le
  refine ⟨(P + 1).factorial, ?_, ?_, ?_⟩
  · exact even_iff_two_dvd.mpr (Nat.dvd_factorial (by norm_num) (by omega))
  · have h1 := Nat.self_le_factorial (P + 1)
    omega
  · intro p hp hpP
    have h2 := hp.two_le
    have hf : (P + 1) * P ≤ (P + 1).factorial := by
      rw [Nat.factorial_succ]
      exact Nat.mul_le_mul_left _ (Nat.self_le_factorial P)
    have h3P : 3 * P ≤ (P + 1) * P := Nat.mul_le_mul_right P (by omega)
    have hge : 3 * p ≤ (P + 1).factorial :=
      calc 3 * p ≤ 3 * P := by omega
        _ ≤ (P + 1) * P := h3P
        _ ≤ (P + 1).factorial := hf
    refine ⟨by omega, ?_⟩
    intro hpr
    have hd : p ∣ (P + 1).factorial - p :=
      Nat.dvd_sub (Nat.dvd_factorial hp.pos (by omega)) dvd_rfl
    rcases hpr.eq_one_or_self_of_dvd p hd with h | h
    · omega
    · omega

end OMA.A298736_R1_H1

open OMA.S_oeis_a298736 OMA.A298736_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a298736_R1.H1 := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
  constructor
  · intro hG n hn
    have hmem := Nat.sInf_mem (mem_nonempty n)
    have hs : s n = sInf {x : ℕ | Even x ∧ pr n < x ∧
        ∀ p : ℕ, p.Prime → p ≤ pr n → (1 < x - p ∧ ¬ (x - p).Prime)} := rfl
    rw [← hs] at hmem
    obtain ⟨hev, hlt, hall⟩ := hmem
    have hP2 : 2 ≤ pr n := (Nat.prime_nth_prime _).two_le
    unfold a
    by_contra hneg
    have hQ : s n + 3 < pr (n + 1) := by omega
    obtain ⟨m, hm⟩ := hev
    obtain ⟨p, q, hp, hq, hpq⟩ := hG m (by omega)
    have hq2 := hq.two_le
    have hpP : p ≤ pr n := le_of_lt_next hn hp (by omega)
    have := (hall p hp hpP).2
    have he : s n - p = q := by omega
    rw [he] at this
    exact this hq
  · intro hA m hm h1 h2 h3
    by_contra hG
    have hG' : ∀ p : ℕ, p.Prime → p < 2 * m → ¬ (2 * m - p).Prime := by
      intro p hp hpm hq
      exact hG ⟨p, 2 * m - p, hp, hq, by omega⟩
    have hm3 : 3 ≤ m := by
      by_contra h
      have hm2 : m = 2 := by omega
      exact hG ⟨2, 2, Nat.prime_two, Nat.prime_two, by omega⟩
    -- the largest prime below 2m
    set P := Nat.findGreatest Nat.Prime (2 * m - 1) with hPdef
    have hPp : P.Prime := Nat.findGreatest_spec (P := Nat.Prime) (by omega : 2 ≤ 2 * m - 1) Nat.prime_two
    have hPle : P ≤ 2 * m - 1 := Nat.findGreatest_le _
    have hP2 := hPp.two_le
    have hPne1 : P ≠ 2 * m - 1 := fun h => h1 (h ▸ hPp)
    have hPne2 : P ≠ 2 * m - 2 := by
      intro h
      have hd : 2 ∣ P := ⟨m - 1, by omega⟩
      rcases hPp.eq_one_or_self_of_dvd 2 hd with h' | h'
      · omega
      · omega
    have hP3 : P ≤ 2 * m - 3 := by omega
    have hgreat : ∀ k, P < k → k ≤ 2 * m - 1 → ¬ k.Prime := fun k hk hk2 =>
      Nat.findGreatest_is_greatest hk hk2
    set n := Nat.count Nat.Prime P + 1 with hn
    have hprn : pr n = P := by
      simp only [pr, hn, Nat.add_sub_cancel]
      exact Nat.nth_count hPp
    have hQp : (pr (n + 1)).Prime := by
      rw [pr_succ]; exact Nat.prime_nth_prime _
    have hQgt : P < pr (n + 1) := by
      rw [pr_succ, ← hprn]
      simp only [pr, hn, Nat.add_sub_cancel]
      exact hmono (by omega)
    have hQ5 : 2 * m + 5 ≤ pr (n + 1) := by
      by_contra hc
      push_neg at hc
      set Q := pr (n + 1) with hQdef
      have hodd : ∀ j, Q = 2 * j → False := by
        intro j hj
        have hd : 2 ∣ Q := ⟨j, hj⟩
        rcases hQp.eq_one_or_self_of_dvd 2 hd with h' | h'
        · omega
        · omega
      by_cases hlow : Q ≤ 2 * m - 1
      · exact hgreat Q hQgt hlow hQp
      · have hcases : Q = 2 * m ∨ Q = 2 * m + 1 ∨ Q = 2 * m + 2 ∨ Q = 2 * m + 3 ∨ Q = 2 * m + 4 := by
          omega
        rcases hcases with h | h | h | h | h
        · exact hodd m h
        · exact h2 (h ▸ hQp)
        · exact hodd (m + 1) (by omega)
        · exact h3 (h ▸ hQp)
        · exact hodd (m + 2) (by omega)
    have hxmem : 2 * m ∈ {x : ℕ | Even x ∧ pr n < x ∧
        ∀ p : ℕ, p.Prime → p ≤ pr n → (1 < x - p ∧ ¬ (x - p).Prime)} := by
      refine ⟨⟨m, by ring⟩, by omega, ?_⟩
      intro p hp hpP
      exact ⟨by omega, hG' p hp (by omega)⟩
    have hsle : s n ≤ 2 * m := Nat.sInf_le hxmem
    have := hA n (by omega)
    unfold a at this
    omega

