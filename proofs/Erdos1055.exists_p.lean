import FormalConjectures.ErdosProblems.«1055»

/-!
Erdos problem 1055: every class `r` contains a prime.

* `a`, `b`: unfolding of the recursive definition (idea reused from the previous proof).
* `d`: if `p` has no class `≤ n`, some prime factor of `p + 1` has no class `< n` (induction on `n`).
* `e`: some prime `q > 3` has no class `< r`: induct on `r`, taking a prime `p ≡ -1 (mod q)` by
  Dirichlet's theorem (the Dirichlet step is reused from the previous proof).
* Descend from such a prime: if it is not of class `r`, then by `d` a smaller prime also has no class
  `< r`. Neither existence nor uniqueness of classes is needed. (The parity reason for `q < p` is also
  reused from the previous proof.)
-/

open Erdos1055 PNat

abbrev F (p : ℕ) := (p + 1).primeFactors

theorem OMA.solution : type_of% @Erdos1055.exists_p := by
  have ⟨a, b⟩ : (∀ p, IsOfClass 1 p ↔ F p ⊆ {2, 3}) ∧ ∀ (n : ℕ+) p, IsOfClass (n + 1) p ↔
      (∀ m ≤ n, ¬ IsOfClass m p) ∧ (∀ q ∈ F p, ∃ m, ∃ _ : m ≤ n, IsOfClass m q) ∧
      ∃ q ∈ F p, ∀ m ≤ n, IsOfClass m q → m = n := by
    unfold IsOfClass caseStrongInductionOn
    refine ⟨fun p ↦ ?_, fun ⟨k + 1, _⟩ p ↦ ?_⟩ <;> (rw [PNat.strongInductionOn]; rfl)
  have d {p} (n : ℕ+) : (∀ m ≤ n, ¬ IsOfClass m p) → ∃ q ∈ F p, ∀ m < n, ¬ IsOfClass m q := by
    refine n.recOn (fun h ↦ ?_) fun n f h ↦ ?_ <;> by_contra! k
    · exact h 1 le_rfl ((a p).2 fun q j ↦ by simpa using k q j)
    have g m (i : m ≤ n) := h m (i.trans (PNat.lt_add_right n 1).le)
    have ⟨q, j, l⟩ := f g
    exact h _ le_rfl ((b n p).2 ⟨g, by simpa [PNat.lt_add_one_iff] using k, q, j,
      fun m i c ↦ i.eq_of_not_lt fun z ↦ l m z c⟩)
  have e (r : ℕ+) : ∃ q > 3, q.Prime ∧ ∀ m < r, ¬ IsOfClass m q := by
    refine r.recOn ⟨5, by norm_num⟩ fun r ⟨q, _, s, l⟩ ↦ ?_
    have ⟨p, g, t, u⟩ := Nat.forall_exists_prime_gt_and_zmodEq 3 (a := -1) s.ne_zero isCoprime_one_left.neg_left
    have j : q ∈ F p := by simpa [s, ← Int.natCast_dvd_natCast] using u.symm.dvd
    refine ⟨p, g, t, fun m ↦ m.recOn (fun _ c ↦ ?_) fun m _ i c ↦ ?_⟩
    · grind [a p]
    have ⟨k, w, z⟩ := ((b m p).1 c).2.1 q j
    exact l k (w.trans_lt (by simpa using i)) z
  intro r
  by_contra! k
  obtain ⟨p, -, s, l⟩ := e r
  induction p using Nat.strongRec with | _ p f =>
  have h m i c := l m (lt_of_le_of_ne i fun x ↦ k p s (x ▸ c)) c
  have ⟨q, j, z⟩ := d r h
  have ⟨t, ⟨c, y⟩, _⟩ := Nat.mem_primeFactors.1 j
  have : p ≠ 2 := by rintro rfl; exact h 1 one_le (by norm_num [a])
  refine f q ?_ t z
  rcases c with _ | _ | c <;> grind [s.eq_two_or_odd, t.eq_two_or_odd, s.two_le]
