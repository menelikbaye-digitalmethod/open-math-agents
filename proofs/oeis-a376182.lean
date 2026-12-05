import OMAStatements.S_oeis_a376182

/-! The even and odd entries each partition their parity class into consecutive row intervals. -/
-- Credit: @STARDUSTLC666

open OMA.S_oeis_a376182

-- Number of even columns in the first n rows.
def B (n : ℕ) : ℤ := (↑(n/2) : ℤ) * ↑((n+1)/2)

lemma adv (n : ℕ) : B (n+1) = B n + ((n+1)/2 : ℕ) := by
  unfold B
  rw [show (n+1+1)/2 = n/2+1 by omega]
  push_cast
  ring

lemma nn (n : ℕ) : 0 ≤ B n := by
  unfold B
  positivity

lemma mono : Monotone B := monotone_nat_of_le_succ fun n => by
  rw [adv]
  omega

lemma lower (n : ℕ) : (n : ℤ) ≤ B (n+1) := by
  induction n <;> [exact nn 1; (rw [adv]; omega)]

lemma locate {t : ℤ} (ht : 0 < t) : ∃ n : ℕ, B n < t ∧ t ≤ B (n+1) := by
  have ex : ∃ n : ℕ, t ≤ B (n+1) := ⟨t.toNat, by have := lower t.toNat; omega⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  rcases h : Nat.find ex with _ | n
  · simpa [B] using ht
  · exact lt_of_not_ge (Nat.find_min ex (m := n) (by omega))

lemma header (n : ℕ) : (2*(n : ℤ)^2 + 4*n + 1 - paritySign n)/4 = 2*B (n+1) := by
  obtain ⟨q, rfl | rfl⟩ : ∃ q, n = 2*q ∨ n = 2*q+1 := ⟨n/2, by omega⟩ <;>
    simp [paritySign, B, show (2*q+1)/2 = q by omega, show (2*q+1+1)/2 = q+1 by omega,
      show (2*q+1+1+1)/2 = q+1 by omega] <;> ring_nf <;> omega

-- Row n+1 starts its even entries just above 2*B n.
-- Its odd entries descend from just below 2*B (n+2).
def V (n k : ℕ) : ℤ := if k%2 = 0 then 2*B n + k else 2*B (n+1+1) - k

lemma entry_at (n k : ℕ) (lo : 1 ≤ k) (hi : k ≤ n+1) : entry ⟨(n+1,k), lo, hi⟩ = V n k := by
  change (2*((n+1 : ℕ) : ℤ)^2 + 4*((n+1 : ℕ) : ℤ) + 1 - paritySign (n+1))/4 -
    (1+paritySign k)*(((n+1 : ℕ) : ℤ)-k)-k = _
  rw [header]
  have h := adv n
  have h' := adv (n+1)
  by_cases e : k%2 = 0 <;> simp [V, paritySign, e] <;> omega

lemma cell_data (p : Cell) :
    ∃ n k : ℕ, ∃ lo : 1 ≤ k, ∃ hi : k ≤ n+1, p = ⟨(n+1,k), lo, hi⟩ := by
  obtain ⟨⟨_ | n,k⟩,lo,hi⟩ := p
  · omega
  · exact ⟨n,k,lo,hi,rfl⟩

lemma bounds {n k : ℕ} {u : ℤ} (lo : 1 ≤ k) (hi : k ≤ n+1) (hu : V n k = u) :
    if u%2 = 0 then B n < u/2 ∧ u/2 ≤ B (n+1) ∧ u = 2*B n + k
    else B (n+1) < (u+1)/2 ∧ (u+1)/2 ≤ B (n+1+1) ∧ u = 2*B (n+1+1)-k := by
  have h := adv n
  have h' := adv (n+1)
  unfold V at hu
  split at hu <;> split <;> omega

lemma occurs (u : ℤ) (hu : 0 < u) : ∃ p : Cell, entry p = u := by
  by_cases parity : u%2 = 0
  · obtain ⟨n, l, r⟩ := locate (t := u/2) (by omega)
    have h := adv n
    refine ⟨⟨(n+1,(u-2*B n).toNat), by omega, by omega⟩, ?_⟩
    rw [entry_at, V, if_pos (by omega)] <;> omega
  · obtain ⟨_ | n, l, r⟩ := locate (t := (u+1)/2) (by omega)
    · norm_num [B] at r
      omega
    · have h := adv (n+1)
      refine ⟨⟨(n+1,(2*B (n+1+1)-u).toNat), by omega, by omega⟩, ?_⟩
      rw [entry_at, V, if_neg (by omega)] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a376182.main := by
  constructor
  · intro p
    obtain ⟨n,k,lo,hi,rfl⟩ := cell_data p
    rw [entry_at n k lo hi]
    have h := bounds lo hi rfl
    have h0 := nn n
    have h1 := nn (n+1)
    split at h <;> omega
  · intro u hu
    obtain ⟨p,hp⟩ := occurs u hu
    refine ⟨p, hp, fun q eq => ?_⟩
    subst hp
    obtain ⟨n,k,lo,hi,rfl⟩ := cell_data p
    obtain ⟨m,j,lo',hi',rfl⟩ := cell_data q
    rw [entry_at n k lo hi, entry_at m j lo' hi'] at eq
    have a := bounds lo hi rfl
    have b := bounds lo' hi' eq
    split_ifs at a b <;> obtain rfl : n = m := (by have := mono.reflect_lt (a.1.trans_le b.2.1); have := mono.reflect_lt (b.1.trans_le a.2.1); omega) <;>
      obtain rfl : k = j := (by omega) <;> rfl
