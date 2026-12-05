import OMAStatements.S_oeis_a302338

-- Problem: A302338, a(n) = 3 n + 2^v(n): under the Collatz conjecture, A006667(n) is the least k
-- such that a^k(n) is a power of two.
-- For x > 0, a(2x) = 2 a(x), so a^j(2x) = 2 a^j(x) and the powers of two among the iterates are
-- the same for x and 2x; for odd n > 1, a(n) = 3n + 1 is the Collatz step and n is not a power of
-- two. Induction on the first time t at which the Collatz trajectory of n reaches 1 then matches
-- the tripling count with the least such k.

namespace A302338Proof

open OMA.S_oeis_a302338

lemma a_pos (x : ℕ) : 0 < a x := by
  unfold a; positivity

lemma a_two_mul {x : ℕ} (hx : 0 < x) : a (2 * x) = 2 * a x := by
  unfold a
  have h : padicValNat 2 (2 * x) = padicValNat 2 x + 1 := by
    rw [padicValNat.mul (by norm_num) hx.ne', padicValNat_self]
    ring
  rw [h, pow_succ]
  ring

lemma iter_two_mul (j : ℕ) : ∀ x : ℕ, 0 < x → a^[j] (2 * x) = 2 * a^[j] x := by
  induction j with
  | zero => intro x _; rfl
  | succ j ih =>
    intro x hx
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, a_two_mul hx, ih _ (a_pos x)]

lemma pow_two_iff_double (y : ℕ) : (∃ e : ℕ, 2 * y = 2 ^ e) ↔ ∃ e : ℕ, y = 2 ^ e := by
  constructor
  · rintro ⟨e, he⟩
    cases e with
    | zero => omega
    | succ e => exact ⟨e, by rw [pow_succ] at he; omega⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e + 1, by rw [pow_succ]; ring⟩

lemma a_odd {n : ℕ} (hn : n % 2 = 1) : a n = 3 * n + 1 := by
  unfold a
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

lemma tripCount_succ (n t : ℕ) :
    tripCount n (t + 1) = (if n % 2 = 1 then 1 else 0) + tripCount (collatz n) t := by
  unfold tripCount
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', add_comm]
  congr 1

lemma key (t : ℕ) : ∀ n : ℕ, 0 < n → collatz^[t] n = 1 → (∀ s < t, collatz^[s] n ≠ 1) →
    IsLeast {j : ℕ | ∃ e : ℕ, a^[j] n = 2 ^ e} (tripCount n t) := by
  induction t with
  | zero =>
    intro n _ h1 _
    simp only [Function.iterate_zero, id] at h1
    subst h1
    have h0 : tripCount 1 0 = 0 := by simp [tripCount]
    rw [h0]
    exact ⟨⟨0, by simp⟩, fun j _ => Nat.zero_le j⟩
  | succ t ih =>
    intro n hn h1 hfirst
    have hn1 : n ≠ 1 := by simpa using hfirst 0 (Nat.succ_pos t)
    have h1' : collatz^[t] (collatz n) = 1 := by
      rw [← Function.iterate_succ_apply]; exact h1
    have hfirst' : ∀ s < t, collatz^[s] (collatz n) ≠ 1 := by
      intro s hs
      rw [← Function.iterate_succ_apply]
      exact hfirst (s + 1) (by omega)
    rw [tripCount_succ]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · -- n = 2m
      have hm : 0 < m := by omega
      have hc : collatz (2 * m) = m := by unfold collatz; rw [if_pos (by omega)]; omega
      rw [hc] at h1' hfirst' ⊢
      have IH := ih m hm h1' hfirst'
      rw [if_neg (by omega), zero_add]
      have hset : {j : ℕ | ∃ e : ℕ, a^[j] (2 * m) = 2 ^ e} = {j : ℕ | ∃ e : ℕ, a^[j] m = 2 ^ e} := by
        ext j
        simp only [Set.mem_setOf_eq]
        rw [iter_two_mul j m hm, pow_two_iff_double]
      rw [hset]
      exact IH
    · -- n = 2m + 1 > 1
      have hodd : (2 * m + 1) % 2 = 1 := by omega
      have hc : collatz (2 * m + 1) = 3 * (2 * m + 1) + 1 := by
        unfold collatz; rw [if_neg (by omega)]
      rw [hc] at h1' hfirst' ⊢
      have IH := ih _ (by omega) h1' hfirst'
      rw [if_pos hodd, Nat.add_comm 1 (tripCount _ t)]
      have hstep : ∀ j, a^[j + 1] (2 * m + 1) = a^[j] (3 * (2 * m + 1) + 1) := by
        intro j
        rw [Function.iterate_succ_apply, a_odd hodd]
      have hnot : ¬ ∃ e : ℕ, a^[0] (2 * m + 1) = 2 ^ e := by
        rintro ⟨e, he⟩
        simp only [Function.iterate_zero, id] at he
        cases e with
        | zero => simp at he; omega
        | succ e => rw [pow_succ] at he; omega
      obtain ⟨hmem, hlow⟩ := IH
      refine ⟨?_, fun j hj => ?_⟩
      · show ∃ e : ℕ, a^[_ + 1] (2 * m + 1) = 2 ^ e
        rw [hstep]; exact hmem
      · cases j with
        | zero => exact absurd hj hnot
        | succ j =>
          have : j ∈ {j : ℕ | ∃ e : ℕ, a^[j] (3 * (2 * m + 1) + 1) = 2 ^ e} := by
            show ∃ e : ℕ, _ = _
            rw [← hstep]; exact hj
          have := hlow this
          omega

end A302338Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a302338.main := by
  intro hC n hn
  have h : ∃ t, OMA.S_oeis_a302338.collatz^[t] n = 1 := hC n hn
  refine ⟨OMA.S_oeis_a302338.tripCount n (Nat.find h), ?_, ?_⟩
  · unfold OMA.S_oeis_a302338.A006667
    rw [dif_pos h]
  · exact A302338Proof.key _ n hn (Nat.find_spec h) (fun s hs => Nat.find_min h hs)
