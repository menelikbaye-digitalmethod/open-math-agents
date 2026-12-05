import OMAStatements.S_oeis_a359509

open OMA.S_oeis_a359509 Nat

namespace XorProof

private theorem pairBase (a x : ℕ) :
    ways (2*a) 2 x = ways a 1 (x/2) := by
  have hh : (2*a+1) ^^^ (2*a) = 1 := by
    change (bit true a ^^^ bit false a) = 1
    rw [xor_bit]; simp [bit]
  simp only [ways, Nat.add_zero, Nat.xor_eq_zero_iff, Nat.xor_assoc, hh]
  split_ifs <;> omega

private theorem doubled (a : ℕ) : ∀ l x : ℕ,
    ways (2*a) (2*(l+1)) x = 2^l * ways a (l+1) (x/2)
  | 0, x => by simpa using pairBase a x
  | l+1, x => by
    rw [show 2*(l+1+1) = (2*(l+1)+1)+1 by omega, ways, ways, ways]
    simp only [doubled a l, Nat.xor_div_two]
    rw [show (2*a+2*(l+1))/2 = a+(l+1) by omega, show (2*a+(2*(l+1)+1))/2 = a+(l+1) by omega]
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [ways.eq_2 a (x/2) (l+1), pow_succ]
    ring

private theorem evenCase (q : ℕ) (hq : 0 < q) :
    ways (2*q+1) 2 (2*q) = 0 ∧ ways (2*q+1) 3 (2*q) = 1 := by
  have e0 : 2*q+1+1 = bit false (q+1) := by change _ = 2*(q+1); omega
  have e1 : 2*q+1+2 = bit true (q+1) := by change _ = 2*(q+1)+1; omega
  simp only [ways, Nat.add_zero, e0,e1]
  simp only [show 2*q = bit false q from rfl,
    xor_bit,  Bool.false_bne, Bool.true_bne, Bool.not_false, Nat.xor_xor_cancel_right]
  have h : q ^^^ (q+1) ≠ 0 := by simp
  have neq : q ≠ q ^^^ (q+1) := fun e => by simpa using congrArg (q ^^^ ·) e
  simp [bit, hq.ne',h, Nat.xor_comm,neq, show 2*q+1 ≠ 2*(q ^^^ (q+1)) by omega]

end XorProof

theorem OMA.solution : type_of% @OMA.S_oeis_a359509.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact ⟨1, XorProof.evenCase q (by omega)⟩
    rcases q.eq_zero_or_pos with rfl | hq
    · exact ⟨0, by decide⟩
    obtain ⟨k,h0,hc⟩ := ih q (by omega) hq
    let d := 2^k
    have hk : k+1 ≤ d := Nat.lt_two_pow_self (n := k)
    have pair (x : ℕ) : ways (2*(q+1)) (2*d) x = 2^(d-1) * ways (q+1) d (x/2) := by
      simpa only [show d-1+1=d by omega] using XorProof.doubled (q+1) (d-1) x
    change ways (q+1) d q = 0 at h0
    change ways (q+1) (d+1) q = 2^(d-k-1) at hc
    rw [ways.eq_2, h0, zero_add] at hc
    refine ⟨k+1, ?_⟩
    rw [pow_succ 2 k, show 2^k*2 = 2*d by omega, show 2*q+1+1 = 2*(q+1) by omega]
    have lo : (2*q+1)/2 = q := by omega
    have hz : ways (2*(q+1)) (2*d) (2*q+1) = 0 := by rw [pair, lo, h0, mul_zero]
    refine ⟨hz, ?_⟩
    rw [ways.eq_2, hz, zero_add, pair, Nat.xor_div_two, lo,
      show (2*(q+1)+2*d)/2 = q+1+d by omega, hc, ← pow_add]
    congr 1
    omega
