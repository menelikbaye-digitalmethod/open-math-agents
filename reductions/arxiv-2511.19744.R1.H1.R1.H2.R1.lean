import OMAReductions.R_arxiv_2511_19744_R1_H1_R1

/-!
The bounded hypothesis has a verified companion. It checks a finite
divisibility certificate rooted at 55. If a positive integer n is a
multiple of a node and has fewer than two Toda primes, at least one
of the two recorded odd primes must divide n. The prime is coprime
to the node, so the product divides n. Each such child is listed
or exceeds the cutoff. This eliminates the full bounded range
without enumerating the integers in it.
-/

namespace OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R1

open OMA.S_arxiv_2511_19744

/-- The bounded range for every positive multiple of 55. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 55 ∣ n → n ≤ 10^60 →
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

/-- The hard first-generation cases above the certified cutoff. -/
def H2 : Prop :=
  ∀ n : ℕ, 10^60 < n → 55 ∣ n →
    ((¬ 3 ∣ n ∧ 23 ∣ n ∧ ∀ p ∈ ({47, 461, 1013, 2531} : Finset ℕ), p ∣ n) ∨
      (3 ∣ n ∧ (({7, 13, 23, 31, 61, 67, 331, 661} : Finset ℕ).filter
        (fun p => ¬ p ∣ n)).card ≤ 1)) →
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H1_R1.H2 := by
  intro h₁ h₂ n hn h55 hd
  rcases le_or_gt n (10^60) with h | h
  · exact h₁ n hn h55 h
  · exact h₂ n h h55 hd

end OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R1
