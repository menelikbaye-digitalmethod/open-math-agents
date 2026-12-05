import OMAReductions.R_oeis_a248136_R1

/-! Write a = n - 1 and b = p - n, so a + b + 1 = p. In ZMod p, by induction on k < p,
C(b, k) = (-1)^k C(a + k, k) (both sides satisfy the same recursion after multiplying by k + 1,
since b - k = -(a + k + 1) mod p). Swapping a and b gives C(a, k) = (-1)^k C(b + k, k).
Extending both sums to k < p (extra terms vanish), each term C(b,k) C(b+k,k) equals
C(a,k) C(a+k,k) in ZMod p, so D(p - n) and D(n - 1) agree mod p. -/

namespace OMA.A248136H1

open OMA.S_oeis_a248136

theorem key (p a b : ℕ) (hp : p.Prime) (hab : a + b + 1 = p) :
    ∀ k, k < p → ((b.choose k : ℕ) : ZMod p) = (-1) ^ k * ((a + k).choose k : ℕ) := by
  have := Fact.mk hp
  have hp0 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  have hb : ((b : ℕ) : ZMod p) = -1 - (a : ZMod p) := by
    have : ((a + b + 1 : ℕ) : ZMod p) = 0 := by rw [hab]; exact hp0
    push_cast at this
    linear_combination this
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have hk0 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    apply mul_right_cancel₀ hk0
    have e1 : (((b.choose (k + 1)) : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p)
        = ((b.choose k : ℕ) : ZMod p) * (-(a : ZMod p) - k - 1) := by
      rw [← Nat.cast_mul, Nat.choose_succ_right_eq, Nat.cast_mul]
      by_cases hkb : k ≤ b
      · rw [Nat.cast_sub hkb, hb]; ring
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have e2 : (((a + (k + 1)).choose (k + 1) : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p)
        = ((a + k + 1 : ℕ) : ZMod p) * (((a + k).choose k : ℕ) : ZMod p) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_one_mul_choose_eq,
        show a + (k + 1) = a + k + 1 by omega]
    rw [e1, mul_assoc, e2, ih]
    push_cast
    ring

theorem D_eq (p m : ℕ) (hm : m < p) :
    D m = ∑ k ∈ Finset.range p, m.choose k * (m + k).choose k := by
  unfold D
  apply Finset.sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x _ hx
    simp at hx
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

theorem sym : ∀ p n : ℕ, p.Prime → 0 < n → n < p → D (p - n) % p = D (n - 1) % p := by
  intro p n hp hn hnp
  rw [← ZMod.natCast_eq_natCast_iff']
  have hab : (n - 1) + (p - n) + 1 = p := by omega
  rw [D_eq p (p - n) (by omega), D_eq p (n - 1) (by omega)]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  rw [key p (n - 1) (p - n) hp hab k hk,
    key p (p - n) (n - 1) hp (by omega) k hk]
  ring

end OMA.A248136H1

theorem OMA.solution : OMA.R_oeis_a248136_R1.H1 := OMA.A248136H1.sym
