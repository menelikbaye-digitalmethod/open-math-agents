import OMAStatements.S_oeis_a293663

-- Reduction oeis-a293663.R1 of A293663: Circular primes that are not repunits.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a293663_R1

open OMA.S_oeis_a293663

-- Mavlo, Absolute prime numbers (1995), Theorems 1 and 2.
-- This classification concerns all digit permutations, including those which are not rotations.
def H1 : Prop := ∀ n : ℕ, 999 < n → ¬ IsRepunit n →
    (∀ w : List ℕ, w.Perm (Nat.digits 10 n) → (Nat.ofDigits 10 w).Prime) →
    let m := (Nat.digits 10 n).length
    11088 ∣ m ∧ ∃ a b : ℕ, a ∈ ({1, 3, 7, 9} : Finset ℕ) ∧
      b ∈ ({1, 3, 7, 9} : Finset ℕ) ∧ a ≠ b ∧
      (Nat.digits 10 n).Perm (b :: List.replicate (m - 1) a)

-- Moving the exceptional digit b to place j gives the indicated arithmetic expression.
def H2 : Prop := ∃ M : ℕ, ∀ m a b : ℕ, M < m → 11088 ∣ m →
    a ∈ ({1, 3, 7, 9} : Finset ℕ) → b ∈ ({1, 3, 7, 9} : Finset ℕ) → a ≠ b →
    ∃ j < m, ¬ (a * (∑ i ∈ (Finset.range m).erase j, 10 ^ i) + b * 10 ^ j).Prime

-- Proper circular primes, OEIS A204844.
def H3 : Prop := {n : ℕ | IsCircularPrime n ∧
    ∃ w : List ℕ, w.Perm (Nat.digits 10 n) ∧ ¬ (Nat.ofDigits 10 w).Prime}.Finite

lemma near_perm {n m a b : ℕ} (hp : (Nat.digits 10 n).Perm (b :: List.replicate (m-1) a))
    (j : ℕ) (hj : j < m) :
    (List.replicate j a ++ b :: List.replicate (m-1-j) a).Perm (Nat.digits 10 n) := by
  apply List.Perm.trans List.perm_middle
  rw [← List.replicate_add, show j + (m-1-j) = m-1 by omega]
  exact hp.symm

lemma repdigit_sum (a n : ℕ) :
    Nat.ofDigits 10 (List.replicate n a) =
      a * ∑ i ∈ Finset.range n, 10 ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', Nat.ofDigits_append, List.length_replicate,
        Nat.ofDigits_singleton, ih, Finset.sum_range_succ]
    ring

lemma one_exception_sum_aux (a b j r : ℕ) :
    Nat.ofDigits 10 (List.replicate j a ++ b :: List.replicate r a) =
      a * (∑ i ∈ (Finset.range (j + 1 + r)).erase j, 10 ^ i) + b * 10 ^ j := by
  induction r with
  | zero =>
    simp [Nat.ofDigits_append, repdigit_sum, Finset.range_add_one, mul_comm]
  | succ r ih =>
    have hj : j ≠ j + 1 + r := by omega
    have hm : j + 1 + r ∉ (Finset.range (j+1+r)).erase j := by simp
    rw [List.replicate_succ', ← List.cons_append, ← List.append_assoc,
      Nat.ofDigits_append, ih, Nat.ofDigits_singleton]
    simp only [List.length_append, List.length_replicate, List.length_cons]
    rw [show j + 1 + (r + 1) = (j+1+r)+1 by omega, Finset.range_add_one,
      Finset.erase_insert_of_ne hj.symm, Finset.sum_insert hm]
    rw [show j + (r + 1) = j+1+r by omega]
    ring

theorem one_exception_sum (a b m j : ℕ) (hj : j < m) :
    Nat.ofDigits 10 (List.replicate j a ++ b :: List.replicate (m-1-j) a) =
      a * (∑ i ∈ (Finset.range m).erase j, 10 ^ i) + b * 10 ^ j := by
  simpa only [show j + 1 + (m - 1 - j) = m by omega] using
    one_exception_sum_aux a b j (m-1-j)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a293663.main := by
  classical
  intro hshape hcomposite hproper
  obtain ⟨M, hM⟩ := hcomposite
  apply ((Set.finite_Iic (max 999 (10 ^ M) : ℕ)).union hproper).subset
  intro n hn
  obtain ⟨hc, hnonrep⟩ := hn
  by_cases hall : ∀ w : List ℕ, w.Perm (Nat.digits 10 n) → (Nat.ofDigits 10 w).Prime
  · left
    change n ≤ max 999 (10 ^ M)
    by_cases hnsmall : n ≤ 999
    · exact hnsmall.trans (Nat.le_max_left _ _)
    obtain ⟨hdiv, a, b, ha, hb, hab, hperm⟩ := hshape n (by omega) hnonrep hall
    have hlen : (Nat.digits 10 n).length ≤ M := by
      by_contra! hlong
      obtain ⟨j, hj, hbad⟩ := hM _ a b hlong hdiv ha hb hab
      have hprime := hall _ (near_perm hperm j hj)
      rw [one_exception_sum a b _ j hj] at hprime
      exact hbad hprime
    exact ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mp hlen).le.trans
      (Nat.le_max_right _ _)
  · right
    push_neg at hall
    exact ⟨hc, hall⟩

end OMA.R_oeis_a293663_R1
