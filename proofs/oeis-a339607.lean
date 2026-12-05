import OMAStatements.S_oeis_a339607

/-!
The greedy list contains a number of each binary weight k. If weight k
never occurs, the list cannot leave the interval below 2^(2^k - 1):
each current weight w in that interval has at most k binary digits.
Appending ones to the digits of w gives an eligible unused number of
weight k in the same interval. Distinctness makes indefinite confinement
to that finite interval impossible.
-/

namespace BinaryWeightPermutation

open OMA.S_oeis_a339607

private def Eligible (L : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ L ∧ Nat.digits 2 (wt (L.getLastD 0)) <:+: Nat.digits 2 m

private theorem eligible_nonempty (L : List ℕ) : {m | Eligible L m}.Nonempty := by
  let w := wt (L.getLastD 0)
  let M := L.sum + 1
  let m := w + 2 ^ (Nat.digits 2 w).length * M
  have hM : M ≤ m := (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left _ _)
  refine ⟨m, by omega, fun hm => ?_, ?_⟩
  · have h := List.le_sum_of_mem hm
    dsimp [M] at hM
    omega
  · change Nat.digits 2 w <:+: Nat.digits 2 m
    dsimp [m]
    rw [← Nat.digits_append_digits (by decide : 0 < 2)]
    exact (List.prefix_append _ _).isInfix

private theorem next_eligible (L : List ℕ) : Eligible L (next L) :=
  Nat.sInf_mem (eligible_nonempty L)

private theorem next_le {L : List ℕ} {m : ℕ} (hm : Eligible L m) : next L ≤ m :=
  Nat.sInf_le (s := {t | Eligible L t}) hm

private theorem positive_mem (n : ℕ) {m : ℕ} (hm : m ∈ terms n) : 0 < m := by
  induction n with
  | zero =>
    have : m = 1 := by simpa [terms] using hm
    omega
  | succ n ih =>
    rw [terms, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact ih hm
    · exact (next_eligible _).1

private theorem terms_nodup (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms, List.nodup_append']
    refine ⟨ih, by simp, ?_⟩
    intro x hx hx'
    have h : x = next (terms n) := List.mem_singleton.mp hx'
    exact (next_eligible (terms n)).2.1 (h ▸ hx)

private theorem terms_length (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem a_succ (n : ℕ) : a (n + 1 + 1) = next (terms n) := by
  simp [a, terms]

private theorem a_mem (n : ℕ) : a (n + 1) ∈ terms n := by
  cases n with
  | zero => simp [a, terms]
  | succ n => rw [a_succ, terms]; simp

private theorem mem_at_index {x : ℕ} {n : ℕ} (hx : x ∈ terms n) :
    ∃ j, j ≤ n ∧ a (j + 1) = x := by
  induction n with
  | zero =>
    have h : x = 1 := by simpa [terms] using hx
    subst x
    exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    rw [terms, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨j, hj, he⟩ := ih hx
      exact ⟨j, by omega, he⟩
    · exact ⟨n + 1, le_rfl, a_succ n⟩

private theorem term_persists {i j : ℕ} (h : i ≤ j) : a (i + 1) ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact a_mem i
  | succ j _ ih =>
    rw [terms]
    exact List.mem_append_left _ ih

private theorem a_injective : Function.Injective (fun n : ℕ => a (n + 1)) := by
  have sep : ∀ {i j : ℕ}, i < j → a (i + 1) ≠ a (j + 1) := by
    intro i j h
    cases j with
    | zero => omega
    | succ j =>
      have hmem := term_persists (show i ≤ j by omega)
      rw [a_succ]
      intro he
      exact (next_eligible (terms j)).2.1 (he ▸ hmem)
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (sep hij h)
  · exact hij
  · exact False.elim (sep hij h.symm)

private theorem wt_le_length (n : ℕ) : wt n ≤ (Nat.digits 2 n).length := by
  simpa [wt] using List.sum_le_card_nsmul (Nat.digits 2 n) 1
    (fun d hd => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hd))

private theorem wt_pos {n : ℕ} (hn : 0 < n) : 0 < wt n := by
  have h := Nat.getLast_digit_ne_zero 2 hn.ne'
  exact (Nat.pos_of_ne_zero h).trans_le (List.le_sum_of_mem (List.getLast_mem _))

private theorem twice_le_pow {k : ℕ} (hk : 0 < k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private theorem padding {w k : ℕ} (hw : 0 < w) (hwk : w < 2 ^ k) :
    ∃ m, 0 < m ∧ wt m = k ∧ Nat.digits 2 w <:+: Nat.digits 2 m ∧ m < 2 ^ (2 ^ k - 1) := by
  let L := Nat.digits 2 w ++ List.replicate (k - wt w) 1
  let m := Nat.ofDigits 2 L
  have hdigit := (Nat.digits_length_le_iff (b := 2) (k := k) (by decide) w).2 hwk
  have hwpos := wt_pos hw
  have hwt := wt_le_length w
  have hk : 0 < k := by omega
  have hL : Nat.digits 2 m = L := by
    apply Nat.digits_ofDigits 2 (by decide) L
    · intro d h
      rcases List.mem_append.mp h with h | h
      · exact Nat.digits_lt_base (by decide) h
      · have := List.eq_of_mem_replicate h
        omega
    · intro h
      by_cases hn : k - wt w = 0
      · simpa [L, hn] using Nat.getLast_digit_ne_zero 2 hw.ne'
      · have hr : List.replicate (k - wt w) (1 : ℕ) ≠ [] := by simp [hn]
        change (Nat.digits 2 w ++ List.replicate (k - wt w) 1).getLast h ≠ 0
        rw [List.getLast_append_of_right_ne_nil _ _ hr, List.getLast_replicate hr]
        decide
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    have hne : Nat.digits 2 w ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hw.ne'
    simp [hz, L, hne] at hL
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · rw [wt, hL]
    simp only [L, List.sum_append_nat, List.sum_replicate, nsmul_eq_mul, mul_one]
    change wt w + (k - wt w) = k
    omega
  · rw [hL]
    exact (List.prefix_append _ _).isInfix
  · apply (Nat.digits_length_le_iff (by decide) m).1
    rw [hL, List.length_append, List.length_replicate]
    have ht := twice_le_pow hk
    omega

private theorem some_weight {k : ℕ} (hk : 0 < k) : ∃ n, wt (a (n + 1)) = k := by
  by_contra! hmiss
  let B := 2 ^ (2 ^ k - 1)
  have hB : 1 < B := by
    have ht := twice_le_pow hk
    have he : 1 ≤ 2 ^ k - 1 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) he
    exact (by decide : 1 < (2 : ℕ) ^ 1).trans_le this
  have hbounded : ∀ n m, m ∈ terms n → m < B := by
    intro n
    induction n with
    | zero =>
      intro m hm
      have : m = 1 := by simpa [terms] using hm
      rwa [this]
    | succ n ih =>
      intro m hm
      rw [terms, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact ih _ hm
      · have ht := ih _ (a_mem n)
        have hp := positive_mem n (a_mem n)
        let w := wt (a (n + 1))
        have hw : w < 2 ^ k := by
          have hlength := (Nat.digits_length_le_iff (b := 2) (k := 2 ^ k - 1) (by decide) _).2 ht
          have hwt := (wt_le_length (a (n + 1))).trans hlength
          have hpow : 0 < (2 : ℕ) ^ k := by positivity
          omega
        obtain ⟨m, hmp, hwgt, hinfx, hlt⟩ := padding (wt_pos hp) hw
        have hm : Eligible (terms n) m := ⟨hmp, fun hmem => by
          obtain ⟨j, _, hj⟩ := mem_at_index hmem
          exact hmiss j (by rw [hj, hwgt]), hinfx⟩
        exact (next_le hm).trans_lt hlt
  have hsub : (terms B).toFinset ⊆ Finset.range B :=
    fun x hx => Finset.mem_range.mpr (hbounded B x (List.mem_toFinset.mp hx))
  have hcard := Finset.card_le_card hsub
  rw [List.card_toFinset, (terms_nodup B).dedup, terms_length, Finset.card_range] at hcard
  omega

private theorem ofDigits_le_of_infix {x m : ℕ} (h : Nat.digits 2 x <:+: Nat.digits 2 m) :
    x ≤ m := by
  obtain ⟨L, R, h⟩ := h
  rw [List.append_assoc] at h
  have he := congrArg (Nat.ofDigits 2) h
  simp only [Nat.ofDigits_append, Nat.ofDigits_digits] at he
  have hh : x ≤ x + 2 ^ (Nat.digits 2 x).length * Nat.ofDigits 2 R := Nat.le_add_right _ _
  have hp := Nat.le_mul_of_pos_left (x + 2 ^ (Nat.digits 2 x).length * Nat.ofDigits 2 R)
    (show 0 < (2 : ℕ)^L.length by positivity)
  omega

theorem solution : type_of% @OMA.S_oeis_a339607.main := by
  constructor
  · intro n m hn hm h
    have h' : a (n - 1 + 1) = a (m - 1 + 1) := by
      rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hm]
    have he := a_injective h'
    omega
  · intro k hk
    obtain ⟨n, hn⟩ := some_weight hk
    by_cases h : k ∈ terms n
    · obtain ⟨j, _, hj⟩ := mem_at_index h
      exact ⟨j + 1, by omega, hj⟩
    · have hel : Eligible (terms n) k := ⟨hk, h, by
        change Nat.digits 2 (wt (a (n + 1))) <:+: Nat.digits 2 k
        rw [hn]⟩
      have hl := next_le hel
      have hr : k ≤ next (terms n) := by
        apply ofDigits_le_of_infix
        have he := (next_eligible (terms n)).2.2
        change Nat.digits 2 (wt (a (n + 1))) <:+: Nat.digits 2 (next (terms n)) at he
        rwa [hn] at he
      exact ⟨n + 1 + 1, by omega, (a_succ n).trans (le_antisymm hl hr)⟩

end BinaryWeightPermutation

theorem OMA.solution : type_of% @OMA.S_oeis_a339607.main :=
  BinaryWeightPermutation.solution
