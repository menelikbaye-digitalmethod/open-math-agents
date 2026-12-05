import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1
import Mathlib

/-!
The Klee exchanges in R1 also force four additional prime squares in each
3-adic branch. The low branch uses the primes 547, 1093, 3319 and 39829.
The high branch uses 2287, 4903, 5419 and 13723. The last exchange in each
branch uses a prime square forced earlier in that branch.
-/

-- The exchange lemma and initial case split below are from @steveDOTdigital,
-- project PR #16221, used under this repository’s license. They are included
-- here because a reduction imports its parent step and Mathlib.

open CarmichaelTotient Nat
namespace CarmichaelExchangeR2

theorem totient_mul_retaining_primes (a b : ℕ)
    (support : ∀ q, q.Prime → q ∣ a → q ∣ b) :
    (a*b).totient = a*b.totient := by
  revert b support
  induction a using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    intro b support
    have hb : p ∣ b := support p hp (dvd_mul_right p a)
    have hab : p ∣ a*b := dvd_mul_of_dvd_right hb a
    have hs : ∀ q, q.Prime → q ∣ a → q ∣ b :=
      fun q hq hqa ↦ support q hq (dvd_mul_of_dvd_right hqa p)
    simp only [Nat.mul_assoc,totient_mul_of_prime_of_dvd hp hab,ih b hs]

theorem forced_square {n d e r p : ℕ} (hn : 0 < n) (prime : p.Prime)
    (split : n = d*(e*r)) (cop : d.Coprime (e*r))
    (suppE : ∀ q, q.Prime → q ∣ e → q ∣ r) (factor : p-1 = e*d.totient)
    (suppP : ∀ q, q.Prime → q ∣ p-1 → q ∣ n) :
    CarmichaelTotientFor n ∨ p^2 ∣ n := by
  by_cases sq : p^2 ∣ n
  · exact Or.inr sq
  left
  have two := prime.two_le
  by_cases divides : p ∣ n
  · obtain ⟨k,hnk⟩ := divides
    have notDiv : ¬ p ∣ k := by
      rintro ⟨t,ht⟩
      exact sq ⟨t,by rw [hnk,ht]; ring⟩
    have kp : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [hnk,h,Nat.mul_zero] at hn
        omega
      · exact h
    have support (q : ℕ) (hq : q.Prime) (hd : q ∣ p-1) : q ∣ k := by
      have qlt : q < p := by
        have := Nat.le_of_dvd (by omega : 0 < p-1) hd
        omega
      have qNot : ¬ q ∣ p := fun h ↦ (Nat.ne_of_lt qlt) ((Nat.dvd_prime_two_le prime hq.two_le).mp h)
      have div := suppP q hq hd
      rw [hnk] at div
      exact (hq.dvd_mul.mp div).resolve_left qNot
    refine ⟨(p-1)*k,Nat.ne_of_lt ?_,?_⟩
    · rw [hnk]
      exact Nat.mul_lt_mul_of_pos_right (by omega) kp
    · rw [hnk,totient_mul_retaining_primes _ _ support,
        totient_mul_of_prime_of_not_dvd prime notDiv]
  · have notDiv : ¬ p ∣ r :=
      fun hr ↦ divides (split ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr e) d)
    refine ⟨p*r,?_ ,?_⟩
    · intro eq
      exact divides (eq ▸ dvd_mul_right p r)
    · calc
        (p*r).totient = (p-1)*r.totient := totient_mul_of_prime_of_not_dvd prime notDiv
        _ = (d*(e*r)).totient := by
          rw [factor,totient_mul cop,totient_mul_retaining_primes _ _ suppE]
          ring
        _ = n.totient := congrArg Nat.totient split.symm

theorem low_three {n e p : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) (low : ¬ 27 ∣ n)
    (hd : 9*e^2 ∣ n) (prime : p.Prime) (pval : p-1=e*6) :
    CarmichaelTotientFor n ∨ p^2 ∣ n := by
  obtain ⟨a,ha⟩ := hd
  have fullSplit : n=9*(e*(e*a)) := by rw [ha]; ring
  have no3 : ¬ 3 ∣ e*(e*a) := by
    rintro ⟨t,ht⟩
    exact low ⟨t,by rw [fullSplit,ht]; ring⟩
  have cop : (9 : ℕ).Coprime (e*(e*a)) :=
    ((prime_three.coprime_iff_not_dvd).mpr no3).pow_left 2
  apply forced_square hn prime fullSplit cop
  · intro q _ hq
    exact dvd_trans hq (dvd_mul_right e a)
  · have v : (9 : ℕ).totient = 6 := by decide
    rwa [v]
  · intro q hq hdiv
    rw [pval] at hdiv
    rcases hq.dvd_mul.mp hdiv with x | x
    · exact dvd_trans x ⟨9*e*a,by rw [fullSplit]; ring⟩
    · exact dvd_trans x h6

theorem unit_factor {n e f p : ℕ} (hn : 0 < n) (hd : e*f ∣ n)
    (prime : p.Prime) (val : p-1=e) (cover : ∀ q, q.Prime → q ∣ e → q ∣ f) :
    CarmichaelTotientFor n ∨ p^2 ∣ n := by
  obtain ⟨a,ha⟩ := hd
  have fullSplit : n=1*(e*(f*a)) := by rw [ha]; ring
  apply forced_square hn prime fullSplit (coprime_one_left _)
  · intro q hq hq'
    exact dvd_trans (cover q hq hq') (dvd_mul_right f a)
  · simpa only [totient_one,Nat.mul_one] using val
  · intro q _ hq
    rw [val] at hq
    exact dvd_trans hq ⟨f*a,by simpa using fullSplit⟩

theorem high_three {n e p : ℕ} (hn : 0 < n) (hd : (3*e)*e ∣ n)
    (prime : p.Prime) (val : p-1=3*e) (e3 : 3 ∣ e) :
    CarmichaelTotientFor n ∨ p^2 ∣ n :=
  unit_factor hn hd prime val (fun _q hq hq' ↦
    (hq.dvd_mul.mp hq').elim (fun x ↦ dvd_trans x e3) id)

end CarmichaelExchangeR2

namespace CarmichaelExchangeR2Base
open CarmichaelExchangeR2

theorem initial_split
    (low : ∀ n : ℕ, 0 < n → 36 ∣ n → 49 ∣ n → 1849 ∣ n → ¬ 27 ∣ n →
      169 ∣ n → 6241 ∣ n → 24649 ∣ n → CarmichaelTotientFor n)
    (high : ∀ n : ℕ, 0 < n → 108 ∣ n → 49 ∣ n → 1849 ∣ n →
      361 ∣ n → 16129 ∣ n → CarmichaelTotientFor n) :
    OMA.R_CarmichaelTotient_charmichaelTotient_R1.H4 := by
  intro n hn h36 h49 h43
  by_cases h27 : 27 ∣ n
  · have h4 : 4 ∣ n := dvd_trans (by decide : 4 ∣ 36) h36
    have h108 : 108 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Coprime 4 27) h4 h27
    have h5292 : 5292 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Coprime 108 49) h108 h49
    rcases high_three (e:=6) (p:=19) hn h108 (by decide) (by decide) (by decide) with h | h19
    · exact h
    rcases high_three (e:=42) (p:=127) hn h5292 (by decide) (by decide) (by decide) with h | h127
    · exact h
    exact high n hn h108 h49 h43 h19 h127
  · have h6 : 6 ∣ n := dvd_trans (by decide : 6 ∣ 36) h36
    rcases low_three (e:=2) (p:=13) hn h6 h27 h36 (by decide) (by decide) with h | h13
    · exact h
    have h6084 : 6084 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Coprime 36 169) h36 h13
    rcases unit_factor (e:=78) (f:=78) (p:=79) hn h6084 (by decide) (by decide)
      (fun _ _ hq ↦ hq) with h | h79
    · exact h
    rcases low_three (e:=26) (p:=157) hn h6 h27 h6084 (by decide) (by decide) with h | h157
    · exact h
    exact low n hn h36 h49 h43 h27 h13 h79 h157

end CarmichaelExchangeR2Base

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R2

open CarmichaelTotient CarmichaelExchangeR2

private theorem square_exchange {n e p : ℕ} (hn : 0 < n) (he : e*e ∣ n)
    (hp : p.Prime) (hval : p-1=e) : CarmichaelTotientFor n ∨ p^2 ∣ n :=
  unit_factor hn he hp hval (fun _ _ h => h)

/-- The branch with three-adic valuation two, after four further exchanges. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 36 ∣ n → 49 ∣ n → 1849 ∣ n → ¬ 27 ∣ n →
  169 ∣ n → 6241 ∣ n → 24649 ∣ n →
  547^2 ∣ n → 1093^2 ∣ n → 3319^2 ∣ n → 39829^2 ∣ n → CarmichaelTotientFor n

/-- The branch with three-adic valuation at least three, after four further exchanges. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 108 ∣ n → 49 ∣ n → 1849 ∣ n →
  361 ∣ n → 16129 ∣ n →
  2287^2 ∣ n → 4903^2 ∣ n → 5419^2 ∣ n → 13723^2 ∣ n → CarmichaelTotientFor n

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R1.H4 := by
  intro low high
  apply CarmichaelExchangeR2Base.initial_split
  · intro n hn h36 h49 h43 h27 h13 h79 h157
    have h6 : 6 ∣ n := dvd_trans (by decide : 6 ∣ 36) h36
    have h9 : 9 ∣ n := dvd_trans (by decide : 9 ∣ 36) h36
    have h49_169 : 49 * 169 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 49 169) h49 h13
    have h547_input : 9 * 91^2 ∣ n :=
      (show 9 * (49*169) ∣ n from
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 (49*169)) h9 h49_169)
    have h1093_input : 9 * 182^2 ∣ n :=
      (show 36 * (49*169) ∣ n from
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 36 (49*169)) h36 h49_169)
    have h49_6241 : 49 * 6241 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 49 6241) h49 h79
    have h3319_input : 9 * 553^2 ∣ n :=
      (show 9 * (49*6241) ∣ n from
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 (49*6241)) h9 h49_6241)
    rcases low_three (p := 547) hn h6 h27 h547_input (by norm_num) (by decide) with h | h547
    · exact h
    rcases low_three (p := 1093) hn h6 h27 h1093_input (by norm_num) (by decide) with h | h1093
    · exact h
    rcases low_three (p := 3319) hn h6 h27 h3319_input (by norm_num) (by decide) with h | h3319
    · exact h
    have h39829_input : 9 * 6638^2 ∣ n :=
      (show 36 * (3319^2) ∣ n from
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 36 (3319^2)) h36 h3319)
    rcases low_three (p := 39829) hn h6 h27 h39829_input (by norm_num) (by decide)
        with h | h39829
    · exact h
    exact low n hn h36 h49 h43 h27 h13 h79 h157 h547 h1093 h3319 h39829
  · intro n hn h108 h49 h43 h19 h127
    have h36 : 36 ∣ n := dvd_trans (by decide : 36 ∣ 108) h108
    have h2287_input : (3 * 762) * 762 ∣ n :=
      (show 108 * 16129 ∣ n from
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 108 16129) h108 h127)
    have h361_1849 : 361 * 1849 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 361 1849) h19 h43
    have h4903_input : 4902 * 4902 ∣ n :=
      (show 36 * (361*1849) ∣ n from
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 36 (361*1849)) h36 h361_1849)
    have h49_1849 : 49 * 1849 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 49 1849) h49 h43
    have h5419_input : (3 * 1806) * 1806 ∣ n :=
      (show 108 * (49*1849) ∣ n from
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 108 (49*1849)) h108 h49_1849)
    rcases high_three (p := 2287) hn h2287_input (by norm_num) (by decide) (by decide)
        with h | h2287
    · exact h
    rcases square_exchange (p := 4903) hn h4903_input (by norm_num) (by decide)
        with h | h4903
    · exact h
    rcases high_three (p := 5419) hn h5419_input (by norm_num) (by decide) (by decide)
        with h | h5419
    · exact h
    have h13723_input : 13722 * 13722 ∣ n :=
      (show 36 * (2287^2) ∣ n from
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 36 (2287^2)) h36 h2287)
    rcases square_exchange (p := 13723) hn h13723_input (by norm_num) (by decide)
        with h | h13723
    · exact h
    exact high n hn h108 h49 h43 h19 h127 h2287 h4903 h5419 h13723

end OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R2
