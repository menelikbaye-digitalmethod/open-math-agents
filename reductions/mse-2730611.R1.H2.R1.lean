import OMAReductions.R_mse_2730611_R1

/-!
The congruence forces n to be squarefree: modulo p, a square divisor p² supplies
a multiple of p copies of one complete residue sum. If n = 2d, the two blocks
modulo d cancel by the sign symmetry of the even-index Fibonacci polynomial.
Thus the only even possibility is n = 2; the remaining cases are odd and squarefree.
-/

namespace OMA.R_mse_2730611_R1_H2_R1

open Polynomial OMA.S_mse_2730611

private theorem fib_sign {R : Type*} [CommRing R] (a : ℤ →+* R) (z : R) (n : ℕ) :
    (fibPoly (2*n)).eval₂ a (-z) = -(fibPoly (2*n)).eval₂ a z ∧
    (fibPoly (2*n+1)).eval₂ a (-z) = (fibPoly (2*n+1)).eval₂ a z := by
  induction n with
  | zero => simp [fibPoly]
  | succ n ih =>
    have hEven : (fibPoly (2*n+2)).eval₂ a (-z) = -(fibPoly (2*n+2)).eval₂ a z := by
      rw [fibPoly]
      simp only [eval₂_add, eval₂_mul, eval₂_X, ih.1, ih.2]
      ring
    have hOdd : (fibPoly ((2*n+1)+2)).eval₂ a (-z) = (fibPoly ((2*n+1)+2)).eval₂ a z := by
      rw [fibPoly, fibPoly]
      simp only [eval₂_add, eval₂_mul, eval₂_X, ih.1, ih.2]
      ring
    exact ⟨by simpa only [show 2*(n+1) = 2*n+2 by omega] using hEven,
      by simpa only [show 2*(n+1)+1 = 2*n+1+2 by omega] using hOdd⟩

private theorem sum_blocks (d k : ℕ) (f : ZMod d → ZMod d) :
    (∑ i ∈ Finset.range (d*k), f i) = (k : ZMod d) * ∑ i ∈ Finset.range d, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp

private theorem sum_cancels (d : ℕ) (f : ZMod d → ZMod d)
    (hf : ∀ z, f (-z) = - f z) :
    (2 : ZMod d) * ∑ i ∈ Finset.range d, f i = 0 := by
  cases d with
  | zero => simp
  | succ d =>
    have hshift :
        (∑ i ∈ Finset.range (d+1), f i) = ∑ i ∈ Finset.range (d+1), f ((i : ZMod (d+1))+1) := by
      have hh := Finset.sum_range_succ (fun i : ℕ => f i) (d+1)
      rw [Finset.sum_range_succ' ] at hh
      simpa [add_comm] using hh.symm
    have hrev : (∑ i ∈ Finset.range (d+1), f ((i : ZMod (d+1))+1)) =
        -(∑ i ∈ Finset.range (d+1), f i) := by
      rw [← Finset.sum_range_reflect (fun i : ℕ => f ((i : ZMod (d+1))+1)), ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [← hf]
      congr 1
      have ht : (d+1-1-i)+1+i = d+1 := by omega
      rw [← add_eq_zero_iff_eq_neg]
      have hz := congrArg (fun j : ℕ => (j : ZMod (d+1))) ht
      simpa [Nat.cast_add] using hz
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr (hshift.trans hrev)

private theorem cast_sum_poly (d n : ℕ) (P : ℤ[X]) :
    ((∑ i ∈ Finset.range n, P.eval (i : ℤ) : ℤ) : ZMod d) =
      ∑ i ∈ Finset.range n, P.eval₂ (Int.castRingHom (ZMod d)) (i : ZMod d) := by
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa using (eval₂_at_apply (p := P) (Int.castRingHom (ZMod d)) (i : ℤ)).symm

private theorem congruence_cast {d n : ℕ} (hdiv : d ∣ n)
    (h : Int.ModEq (n : ℤ) (∑ i ∈ Finset.range n, (fibPoly n).eval (i : ℤ)) (-1)) :
    (∑ i ∈ Finset.range n, (fibPoly n).eval₂ (Int.castRingHom (ZMod d)) (i : ZMod d)) = -1 := by
  rw [← cast_sum_poly]
  have hm : Int.ModEq (d : ℤ) _ (-1) := h.of_dvd (by exact_mod_cast hdiv)
  simpa using (ZMod.intCast_eq_intCast_iff _ _ d).mpr hm

private theorem force_squarefree (n : ℕ)
    (h : Int.ModEq (n : ℤ) (∑ i ∈ Finset.range n, (fibPoly n).eval (i : ℤ)) (-1)) :
    Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hsq
  obtain ⟨k, hk⟩ := hsq
  have hpdiv : p ∣ n := ⟨p*k, by rw [hk]; ring⟩
  have he := congruence_cast hpdiv h
  nth_rw 1 [show n = p*(p*k) by rw [hk]; ring] at he
  rw [sum_blocks p (p*k) (fun z => (fibPoly n).eval₂ (Int.castRingHom _) z)] at he
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have : Fact p.Prime := ⟨hp⟩
  have hz : (0 : ZMod p) = -1 := by simpa [Nat.cast_mul, hp0] using he
  exact (show (0 : ZMod p) ≠ 1 from zero_ne_one) (by simpa using congrArg Neg.neg hz)

private theorem force_two (d : ℕ)
    (h : Int.ModEq ((2*d : ℕ) : ℤ)
      (∑ i ∈ Finset.range (2*d), (fibPoly (2*d)).eval (i : ℤ)) (-1)) :
    d ∣ 1 := by
  have he := congruence_cast (dvd_mul_left d 2) h
  nth_rw 1 [mul_comm 2 d] at he
  rw [sum_blocks d 2 (fun z => (fibPoly (2*d)).eval₂ (Int.castRingHom _) z)] at he
  have hz := sum_cancels d (fun z => (fibPoly (2*d)).eval₂ (Int.castRingHom _) z)
    (fun z => (fib_sign (Int.castRingHom (ZMod d)) z d).1)
  norm_num only [Nat.cast_ofNat] at he
  rw [hz] at he
  exact (ZMod.natCast_eq_zero_iff 1 d).mp (by simpa using (congrArg Neg.neg he).symm)

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Squarefree n → n % 4 = 1 →
    Int.ModEq (n : ℤ) (∑ k ∈ Finset.range n, (fibPoly n).eval (k : ℤ)) (-1) → n.Prime

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Squarefree n → n % 4 = 3 →
    Int.ModEq (n : ℤ) (∑ k ∈ Finset.range n, (fibPoly n).eval (k : ℤ)) (-1) → n.Prime

theorem main : H1 → H2 → OMA.R_mse_2730611_R1.H2 := by
  intro h1 h2 n hn h
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨d, hd⟩ := he
    rw [← two_mul] at hd
    subst n
    have hd := Nat.dvd_one.mp (force_two d h)
    simpa [hd] using Nat.prime_two
  · have hodd := Nat.odd_iff.mp ho
    have hmod : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases hmod with hmod | hmod
    · exact h1 n hn (force_squarefree n h) hmod h
    · exact h2 n hn (force_squarefree n h) hmod h

end OMA.R_mse_2730611_R1_H2_R1
