import OMAStatements.S_oeis_a353408
import Mathlib

-- Reduction oeis-a353408.R1 of A353408: a(n) is the least new prime number such that a(n) + a(n-1) is a semiprime.
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The first conjunct (a(n) ≡ 11 mod 12 for n ≥ 4) is proved here from H1 alone:
-- * a(1..4) = 2, 7, 3, 11 is computed;
-- * if p ≡ 11 (mod 12) and q ∉ {2, 3} is a prime with p + q a semiprime, then q ≡ 11 (mod 12),
--   since otherwise 4 or 6 divides p + q > 12, giving at least three prime factors;
-- * H1 (a Dickson-type prime pattern: infinitely many primes q with (p + q)/2 prime) makes every
--   `sInf` in the definition of the sequence range over a nonempty set: take q larger than every
--   earlier term, then p + q = 2 * ((p + q) / 2) is a semiprime.
-- H2 is the surjectivity conjecture (second conjunct), which is left as is.

namespace OMA.R_oeis_a353408_R1

open OMA.S_oeis_a353408

/-- For every prime `p ≡ 11 (mod 12)` there are arbitrarily large primes `q` with `(p + q) / 2`
prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 11 → ∀ N : ℕ, ∃ q : ℕ, N < q ∧ q.Prime ∧ ((p + q) / 2).Prime

/-- Every prime `≡ 11 (mod 12)` occurs in the sequence. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 12 = 11 → ∃ n : ℕ, 1 ≤ n ∧ a n = p

lemma len_mul (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).primeFactorsList.length = x.primeFactorsList.length + y.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul hx hy).length_eq, List.length_append]

lemma len_pos (y : ℕ) (hy : 2 ≤ y) : 1 ≤ y.primeFactorsList.length := by
  have : y.primeFactorsList ≠ [] := by
    rw [ne_eq, Nat.primeFactorsList_eq_nil]
    omega
  exact List.length_pos_of_ne_nil this

lemma len_ge3 (m d : ℕ) (hd : d = 4 ∨ d = 6) (hdm : d ∣ m) (hm : 2 * d ≤ m) :
    3 ≤ m.primeFactorsList.length := by
  obtain ⟨k, rfl⟩ := hdm
  have hk : 2 ≤ k := by rcases hd with rfl | rfl <;> omega
  rw [len_mul d k (by omega) (by omega)]
  have := len_pos k hk
  have hd2 : d.primeFactorsList.length = 2 := by
    rcases hd with rfl | rfl <;> simp [Nat.primeFactorsList_ofNat]
  omega

/-- The residue argument: a semiprime sum with `p ≡ 11 (mod 12)` forces `q ≡ 11 (mod 12)`. -/
lemma mod_lemma (p q : ℕ) (hp12 : p % 12 = 11) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hs : (p + q).primeFactorsList.length = 2) : q % 12 = 11 := by
  have h2 : ¬ 2 ∣ q := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h).symm
  have h3 : ¬ 3 ∣ q := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h).symm
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    omega
  by_contra hne
  have : q % 12 = 1 ∨ q % 12 = 5 ∨ q % 12 = 7 := by omega
  rcases this with h | h | h
  · have := len_ge3 (p + q) 4 (Or.inl rfl) (by omega) (by omega)
    omega
  · have := len_ge3 (p + q) 4 (Or.inl rfl) (by omega) (by omega)
    omega
  · have := len_ge3 (p + q) 6 (Or.inr rfl) (by omega) (by omega)
    omega

lemma next1 : next [2] = 7 := by
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le ⟨by norm_num, by simp, by simp [Nat.primeFactorsList_ofNat]⟩
  · refine le_csInf ?_ ?_
    · exact ⟨7, by norm_num, by simp, by simp [Nat.primeFactorsList_ofNat]⟩
    rintro m ⟨hm, hml, hs⟩
    by_contra h
    push Not at h
    interval_cases m <;> first
      | (norm_num at hm; done) | (simp at hml; done) | (simp [Nat.primeFactorsList_ofNat] at hs)

lemma next2 : next [7, 2] = 3 := by
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le ⟨by norm_num, by simp, by simp [Nat.primeFactorsList_ofNat]⟩
  · refine le_csInf ?_ ?_
    · exact ⟨3, by norm_num, by simp, by simp [Nat.primeFactorsList_ofNat]⟩
    rintro m ⟨hm, hml, hs⟩
    by_contra h
    push Not at h
    interval_cases m <;> first
      | (norm_num at hm; done) | (simp at hml; done) | (simp [Nat.primeFactorsList_ofNat] at hs)

lemma next3 : next [3, 7, 2] = 11 := by
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le ⟨by norm_num, by simp, by simp [Nat.primeFactorsList_ofNat]⟩
  · refine le_csInf ?_ ?_
    · exact ⟨11, by norm_num, by simp, by simp [Nat.primeFactorsList_ofNat]⟩
    rintro m ⟨hm, hml, hs⟩
    by_contra h
    push Not at h
    interval_cases m <;> first
      | (norm_num at hm; done) | (simp at hml; done) | (simp [Nat.primeFactorsList_ofNat] at hs)

lemma terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

lemma terms3 : terms 3 = [11, 3, 7, 2] := by
  have t0 : terms 0 = [2] := rfl
  rw [terms_succ, terms_succ, terms_succ, t0, next1, next2, next3]

lemma mem_mono (x k : ℕ) (h : x ∈ terms k) : ∀ j, x ∈ terms (k + j)
  | 0 => h
  | j + 1 => by
    rw [← Nat.add_assoc, terms_succ]
    exact List.mem_cons_of_mem _ (mem_mono x k h j)

lemma two_mem (j : ℕ) : 2 ∈ terms (3 + j) := mem_mono 2 3 (by rw [terms3]; simp) j

lemma three_mem (j : ℕ) : 3 ∈ terms (3 + j) := mem_mono 3 3 (by rw [terms3]; simp) j

/-- One step of the sequence, given H1. -/
lemma step (h1 : H1) (l : List ℕ) (hp : (l.headD 0).Prime) (hp12 : l.headD 0 % 12 = 11)
    (h2 : 2 ∈ l) (h3 : 3 ∈ l) : next l % 12 = 11 ∧ (next l).Prime := by
  have hne : {m : ℕ | m.Prime ∧ m ∉ l ∧ (l.headD 0 + m).primeFactorsList.length = 2}.Nonempty := by
    obtain ⟨q, hqN, hq, hr⟩ := h1 (l.headD 0) hp hp12 l.sum
    have h3s := List.le_sum_of_mem h3
    refine ⟨q, hq, fun hql => ?_, ?_⟩
    · have := List.le_sum_of_mem hql
      omega
    · have hodd : ¬ 2 ∣ q := fun h =>
        absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h) (by omega)
      have heq : l.headD 0 + q = 2 * ((l.headD 0 + q) / 2) := by omega
      rw [heq, len_mul 2 _ (by norm_num) hr.ne_zero, Nat.primeFactorsList_prime Nat.prime_two,
        Nat.primeFactorsList_prime hr]
      rfl
  have hmem : (next l).Prime ∧ next l ∉ l ∧ (l.headD 0 + next l).primeFactorsList.length = 2 :=
    Nat.sInf_mem hne
  obtain ⟨hq, hql, hs⟩ := hmem
  refine ⟨mod_lemma _ _ hp12 hq (fun h => hql (h ▸ h2)) (fun h => hql (h ▸ h3)) hs, hq⟩

lemma main_ind (h1 : H1) : ∀ j, (terms (3 + j)).headD 0 % 12 = 11 ∧ ((terms (3 + j)).headD 0).Prime
  | 0 => by rw [Nat.add_zero, terms3]; norm_num
  | j + 1 => by
    obtain ⟨ha, hb⟩ := main_ind h1 j
    rw [← Nat.add_assoc, terms_succ]
    exact step h1 _ hb ha (two_mem j) (three_mem j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353408.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, h2⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = 3 + j + 1 := ⟨n - 4, by omega⟩
  unfold a
  rw [Nat.add_sub_cancel]
  exact (main_ind h1 j).1

end OMA.R_oeis_a353408_R1
