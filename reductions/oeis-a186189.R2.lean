import OMAStatements.S_oeis_a186189

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a186189_R2

open OMA.S_oeis_a186189

private theorem word_prefix {m n : ℕ} (h : m ≤ n) :
    kolakoskiPrefix m <+: kolakoskiPrefix n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n _ ih =>
    apply ih.trans
    exact ⟨_, rfl⟩

private theorem count_mono : Monotone countTwos := by
  intro m n h
  have hp := ((word_prefix h).take m).trans (List.take_prefix_take_left h)
  obtain ⟨tail, ht⟩ := hp
  unfold countTwos
  rw [← ht, List.count_append]
  omega

/-- The largest input with binary logarithm `j-1` needs at most `j` iterations. -/
def H1 : Prop := ∀ j : ℕ, 0 < j → (countTwos^[j]) (2 ^ j - 1) ≤ 1

/-- The smallest input with binary logarithm `j+1` needs more than `j` iterations. -/
def H2 : Prop := ∀ j : ℕ, 0 < j → 1 < (countTwos^[j]) (2 ^ (j + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186189.main := by
  classical
  intro h₁ h₂ n hn
  let l := Nat.log 2 n
  have hlow : 2 ^ l ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hupp : n < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hit : (countTwos^[l + 1]) n ≤ 1 :=
    ((count_mono.iterate (l + 1)) (show n ≤ 2 ^ (l + 1) - 1 by omega)).trans
      (h₁ (l + 1) (by omega))
  have hex : ∃ j : ℕ, 0 < j ∧ (countTwos^[j]) n ≤ 1 := ⟨l + 1, by omega, hit⟩
  let k := Nat.find hex
  have hk : 0 < k ∧ (countTwos^[k]) n ≤ 1 := Nat.find_spec hex
  have hkhi : k ≤ l + 1 := Nat.find_min' hex ⟨by omega, hit⟩
  have hklo : l ≤ k := by
    by_contra! hkl
    have hp : 2 ^ (k + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) (by omega)
    have hiter : (countTwos^[k]) (2 ^ (k + 1)) ≤ (countTwos^[k]) n :=
      count_mono.iterate k (hp.trans hlow)
    exact (not_le_of_gt (h₂ k hk.1)) (hiter.trans hk.2)
  refine ⟨k, ⟨hk, ?_⟩, ?_⟩
  · intro j hj
    exact Nat.find_min' hex hj
  · change k = l ∨ k = l + 1
    omega

end OMA.R_oeis_a186189_R2
