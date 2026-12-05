import OMAStatements.S_oeis_a347755

-- Reduction oeis-a347755.R3 of A347755: least k not among A347113(1..n).
-- Credit: @Alexander39t51
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Idea. A prime q can enter A347113 only right after a term v with q | v + 1 and v + 1 >= 2q
-- (proved below as prime_entry). H1 is a growth bound: every composite c >= 8 has appeared by
-- index 3c/2 + 1 (numerically index(c) <= 1.08 c for c > 1000; worst case c = 9 at index 14).
-- H2 says some prime q below c is still waiting for its entry term at that index. This is weaker
-- than R2.H2 (q is not required to exceed c/2): numerically the latest-triggered prime below c is
-- first triggered near index 3c, about twice the required bound. If the least missing number c were
-- composite, every prime below c would already be in, so by prime_entry each would have had its
-- entry term before index 3c/2 + 1 by H1, contradicting H2. The cases c = 4 and c = 6 are checked
-- directly. H1 and H2 were checked numerically for every composite c < 200000 (600000 terms).

namespace OMA.R_oeis_a347755_R3

open OMA.S_oeis_a347755

def H1 : Prop := ∀ c : ℕ, 8 ≤ c → ¬ c.Prime → c ∈ OMA.S_oeis_a347755.terms (3 * c / 2 + 1)

def H2 : Prop := ∀ c : ℕ, 8 ≤ c → ¬ c.Prime →
  ∃ q : ℕ, q.Prime ∧ q < c ∧
    ∀ v ∈ OMA.S_oeis_a347755.terms (3 * c / 2 + 1), ¬ (2 * q ≤ v + 1 ∧ q ∣ v + 1)

lemma cand_nonempty (l : List ℕ) (hl : 0 < l.headD 0) : {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ l.headD 0 + 1 ∧ 1 < Nat.gcd k (l.headD 0 + 1)}.Nonempty := by
  set j := l.headD 0 + 1 with hj
  obtain ⟨N, hN⟩ : ∃ N, ∀ x ∈ l, x < N := ⟨l.sum + 1, fun x hx => by
    have := List.le_sum_of_mem hx; omega⟩
  refine ⟨j * (N + 2), by positivity, ?_, ?_, ?_⟩
  · intro h
    have := hN _ h
    have : N + 2 ≤ j * (N + 2) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · intro h
    have : j * 1 < j * (N + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  · rw [Nat.gcd_eq_right (Dvd.intro _ rfl)]; omega

lemma next_cand (l : List ℕ) (hl : 0 < l.headD 0) : 0 < next l ∧ next l ∉ l ∧ next l ≠ l.headD 0 + 1 ∧ 1 < Nat.gcd (next l) (l.headD 0 + 1) :=
  Nat.sInf_mem (cand_nonempty l hl)

lemma next_eq (l : List ℕ) (k : ℕ) (hk : 0 < k ∧ k ∉ l ∧ k ≠ l.headD 0 + 1 ∧ 1 < Nat.gcd k (l.headD 0 + 1))
    (hmin : ∀ m < k, ¬ (0 < m ∧ m ∉ l ∧ m ≠ l.headD 0 + 1 ∧ 1 < Nat.gcd m (l.headD 0 + 1))) :
    next l = k := by
  apply le_antisymm (Nat.sInf_le hk)
  by_contra h
  push Not at h
  have hne : {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ l.headD 0 + 1 ∧ 1 < Nat.gcd k (l.headD 0 + 1)}.Nonempty := ⟨k, hk⟩
  exact hmin _ h (Nat.sInf_mem hne)

lemma terms_ne_nil (n : ℕ) : terms n ≠ [] := by
  cases n <;> simp [terms]

lemma terms_pos_aux : ∀ n, (∀ x ∈ terms n, 0 < x) := by
  intro n
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have hh : 0 < (terms n).headD 0 := by
      cases h : terms n with
      | nil => exact absurd h (terms_ne_nil n)
      | cons a t => simp only [List.headD_cons]; exact ih a (by simp [h])
    intro x hx
    simp only [terms, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (next_cand _ hh).1
    · exact ih x hx

lemma head_pos (n : ℕ) : 0 < (terms n).headD 0 := by
  cases h : terms n with
  | nil => exact absurd h (terms_ne_nil n)
  | cons a t => simp only [List.headD_cons]; exact terms_pos_aux n a (by simp [h])

lemma head_mem (n : ℕ) : (terms n).headD 0 ∈ terms n := by
  cases h : terms n with
  | nil => exact absurd h (terms_ne_nil n)
  | cons a t => simp

lemma terms_mono {n m : ℕ} (h : n ≤ m) : ∀ x ∈ terms n, x ∈ terms m := by
  induction h with
  | refl => exact fun x hx => hx
  | step _ ih => intro x hx; simp only [terms, List.mem_cons]; exact Or.inr (ih x hx)

lemma one_mem (n : ℕ) : 1 ∈ terms n := terms_mono (Nat.zero_le n) 1 (by simp [terms])

/-- A prime enters the sequence only right after a term `v` with `q ∣ v + 1` and `2q ≤ v + 1`. -/
lemma prime_entry (q : ℕ) (hq : q.Prime) : ∀ n, q ∈ terms n →
    ∃ v ∈ terms n, 2 * q ≤ v + 1 ∧ q ∣ v + 1 := by
  intro n
  induction n with
  | zero =>
    intro h; simp [terms] at h; subst h; exact absurd hq Nat.not_prime_one
  | succ n ih =>
    intro h
    simp only [terms, List.mem_cons] at h
    rcases h with h | h
    · obtain ⟨_, _, hne, hg⟩ := next_cand _ (head_pos n)
      rw [← h] at hne hg
      set v := (terms n).headD 0
      have hdvd : q ∣ v + 1 := by
        rcases (Nat.coprime_or_dvd_of_prime hq (v + 1)) with hc | hd
        · rw [Nat.Coprime] at hc; omega
        · exact hd
      refine ⟨v, ?_, ?_, hdvd⟩
      · simp only [terms, List.mem_cons]; exact Or.inr (head_mem n)
      · obtain ⟨t, ht⟩ := hdvd
        have hq2 := hq.two_le
        rcases t with _ | _ | t
        · omega
        · omega
        · rw [ht]; nlinarith
    · obtain ⟨v, hv, h1, h2⟩ := ih h
      exact ⟨v, by simp only [terms, List.mem_cons]; exact Or.inr hv, h1, h2⟩

lemma mex_spec (n : ℕ) : 0 < sInf {k : ℕ | 0 < k ∧ k ∉ terms n} ∧ sInf {k : ℕ | 0 < k ∧ k ∉ terms n} ∉ terms n ∧ ∀ k, 0 < k → k < sInf {k : ℕ | 0 < k ∧ k ∉ terms n} → k ∈ terms n := by
  have hne : {k : ℕ | 0 < k ∧ k ∉ terms n}.Nonempty := by
    refine ⟨(terms n).sum + 1, by omega, fun h => ?_⟩
    have := List.le_sum_of_mem h; omega
  have hm := Nat.sInf_mem hne
  refine ⟨hm.1, hm.2, fun k hk hlt => ?_⟩
  by_contra hc
  exact Nat.notMem_of_lt_sInf hlt ⟨hk, hc⟩

lemma terms_1 : terms 1 = [4, 1] := by
  show next (terms 0) :: terms 0 = _
  rw [show terms 0 = [1] from rfl, next_eq [1] 4 (by decide) (by decide)]

lemma terms_2 : terms 2 = [10, 4, 1] := by
  show next (terms 1) :: terms 1 = _
  rw [terms_1, next_eq [4, 1] 10 (by decide) (by decide)]

lemma terms_3 : terms 3 = [22, 10, 4, 1] := by
  show next (terms 2) :: terms 2 = _
  rw [terms_2, next_eq [10, 4, 1] 22 (by decide) (by decide)]

lemma terms_4 : terms 4 = [46, 22, 10, 4, 1] := by
  show next (terms 3) :: terms 3 = _
  rw [terms_3, next_eq [22, 10, 4, 1] 46 (by decide) (by decide)]

lemma terms_5 : terms 5 = [94, 46, 22, 10, 4, 1] := by
  show next (terms 4) :: terms 4 = _
  rw [terms_4, next_eq [46, 22, 10, 4, 1] 94 (by decide) (by decide)]

lemma terms_6 : terms 6 = [5, 94, 46, 22, 10, 4, 1] := by
  show next (terms 5) :: terms 5 = _
  rw [terms_5, next_eq [94, 46, 22, 10, 4, 1] 5 (by decide) (by decide)]

lemma terms_7 : terms 7 = [2, 5, 94, 46, 22, 10, 4, 1] := by
  show next (terms 6) :: terms 6 = _
  rw [terms_6, next_eq [5, 94, 46, 22, 10, 4, 1] 2 (by decide) (by decide)]

lemma terms_8 : terms 8 = [6, 2, 5, 94, 46, 22, 10, 4, 1] := by
  show next (terms 7) :: terms 7 = _
  rw [terms_7, next_eq [2, 5, 94, 46, 22, 10, 4, 1] 6 (by decide) (by decide)]

lemma mex_ne_four (n : ℕ) : sInf {k : ℕ | 0 < k ∧ k ∉ terms n} ≠ 4 := by
  intro h
  obtain ⟨_, hnot, hall⟩ := mex_spec n
  rw [h] at hnot hall
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (hall 2 (by norm_num) (by norm_num)) (by simp [terms])
  · exact hnot (terms_mono (Nat.one_le_iff_ne_zero.mpr (by omega)) 4 (by rw [terms_1]; simp))

lemma mex_ne_six (n : ℕ) : sInf {k : ℕ | 0 < k ∧ k ∉ terms n} ≠ 6 := by
  intro h
  obtain ⟨_, hnot, hall⟩ := mex_spec n
  rw [h] at hnot hall
  rcases Nat.lt_or_ge n 8 with hn | hn
  · have h3 := hall 3 (by norm_num) (by norm_num)
    have : (3 : ℕ) ∈ terms 7 := terms_mono (by omega) 3 h3
    rw [terms_7] at this; simp at this
  · exact hnot (terms_mono hn 6 (by rw [terms_8]; simp))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347755.main := by
  intro h1 h2 n0
  rcases n0 with _ | n
  · left; simp [OMA.S_oeis_a347755.a]
  right
  have ha : OMA.S_oeis_a347755.a (n + 1) = sInf {k : ℕ | 0 < k ∧ k ∉ terms n} := by
    simp [OMA.S_oeis_a347755.a]
  rw [ha]
  obtain ⟨hpos, hnot, hall⟩ := mex_spec n
  set c := sInf {k : ℕ | 0 < k ∧ k ∉ terms n} with hc
  by_contra hcp
  have h1c : c ≠ 1 := fun h => hnot (h ▸ one_mem n)
  have h2c : c ≠ 2 := fun h => hcp (h ▸ Nat.prime_two)
  have h3c : c ≠ 3 := fun h => hcp (h ▸ Nat.prime_three)
  have h5c : c ≠ 5 := fun h => hcp (h ▸ Nat.prime_five)
  have h7c : c ≠ 7 := fun h => hcp (h ▸ (by norm_num : Nat.Prime 7))
  have h4c : c ≠ 4 := mex_ne_four n
  have h6c : c ≠ 6 := mex_ne_six n
  have h8 : 8 ≤ c := by omega
  have hn : n < 3 * c / 2 + 1 := by
    by_contra hge
    exact hnot (terms_mono (by omega) c (h1 c h8 hcp))
  obtain ⟨q, hq, hq2, hv⟩ := h2 c h8 hcp
  have hqmem : q ∈ terms n := hall q hq.pos hq2
  obtain ⟨v, hvm, hv1, hv2⟩ := prime_entry q hq n hqmem
  exact hv v (terms_mono hn.le v hvm) ⟨hv1, hv2⟩

end OMA.R_oeis_a347755_R3
