import OMAReductions.R_arxiv_2604_17847_R1_H2_R1

open OMA.S_arxiv_2604_17847

/-! Nested reduction: inequality of the Pisano periods at `q` and `q^2` implies
the excluded square-divisibility step via the parent's `stable_selected_iff`. -/

namespace OMA.R_arxiv_2604_17847_R1_H2_R1_H1_R1

open OMA.S_arxiv_2604_17847

/-- Open core: a large prime with the given non-companion totient conditions
has strictly smaller Pisano period at `q^2` than at `q`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 1000 < q → 96 < pisano q →
    let h := pisano q / 2
    (¬ (q ∣ (ordCompl[q] (Nat.fib h)).totient ∨
        q ∣ (ordCompl[q] (ordCompl[2*q+1] (2*Nat.fib (h+1) - Nat.fib h))).totient)) → q % 15 ≠ 8 →
    pisano (q^2) ≠ pisano q

/-- Upstream-proved stable-prime square test. -/
def H2 : Prop :=
  ∀ {q : ℕ}, q.Prime → 5 < q →
    (pisano (q^2) = pisano q ↔
      q^2 ∣ Nat.fib (if q%5 = 1 ∨ q%5 = 4 then q-1 else q+1))

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1_H2_R1.H1 := by
  intro hcore hbridge
  intro q hq hbig hper hval hnot hmod15
  exact (not_congr (hbridge hq (by omega))).mp (hcore q hq hbig hper hnot hmod15)

end OMA.R_arxiv_2604_17847_R1_H2_R1_H1_R1
