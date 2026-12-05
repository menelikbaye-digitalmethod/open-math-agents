import OMAStatements.S_oeis_a238732

/-!
# Square quotient bands for prime windows

Credit @parton69 (Codex, gpt-6), @coleman415 for the statement, and
@bepolabs and @perturbedmuffin for the prime-window observations in
desk notes #454464 and #622013. The conjecture is due to Zhi-Wei Sun.

If the quotient of n-2 by m is a square, the prime 2 gives the witness.
A quotient one above a square also gives a witness by Bertrand's
postulate. This proves a pair of complete bands for every square
and every admissible m. Bertrand also settles the widths 4*m ≥ n.
The residual problem involves positive
square quotients with no prime in the first window.
-/

namespace OMA.R_oeis_a238732_R1

private theorem witness_in_next_band {m n t : ℕ} (hm : 2 < m) (hn : 2 < n)
    (hq : (n-2)/m=t^2+1) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare ((n-p)/m) := by
  by_cases ht : t=0
  · refine ⟨2,by decide,hn,?_⟩
    rw [hq,ht]
    exact ⟨1,by decide⟩
  let r := (n-2)%m
  have hr : r < m := Nat.mod_lt _ (by omega)
  have hn' : n=m*t^2+(m+r+2) := by
    have hd := Nat.mod_add_div (n-2) m
    change r+m*((n-2)/m)=n-2 at hd
    rw [hq,Nat.mul_add,mul_one] at hd
    omega
  obtain ⟨p,hp,hpl,hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (r+2) (by omega)
  have hpstrict : p < 2*(r+2) := by
    by_contra! hle
    have h := hp.eq_two_or_odd
    omega
  have hpb : p ≤ m+r+2 := by omega
  have hnstrict : p < n := by
    have hm0 : 0 < m := by omega
    have ht0 : 0 < t := by omega
    have hmul : 0 < m*t^2 := by positivity
    omega
  have hdivlo : t^2 ≤ (n-p)/m :=
    (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rw [Nat.mul_comm]; omega)
  have hdivhi : (n-p)/m < t^2+1 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by rw [Nat.mul_comm,Nat.mul_add,mul_one]; omega)
  have hrq : (n-p)/m=t^2 := by omega
  refine ⟨p,hp,hnstrict,?_⟩
  rw [hrq]
  exact ⟨t,by rw [pow_two]⟩

private theorem witness_for_large_width {m n : ℕ} (hm : 2 < m) (hn : 2 < n)
    (hwidth : n ≤ 4*m) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare ((n-p)/m) := by
  let x := (n-1)/2
  have hx : x ≠ 0 := by dsimp [x]; omega
  obtain ⟨p,hp,hpl,hpu⟩ := Nat.exists_prime_lt_and_le_two_mul x hx
  have hpPar := hp.eq_two_or_odd
  have hpn : p < n := by dsimp [x] at hpu; omega
  have hgap : n-p < 2*m := by dsimp [x] at hpl; omega
  have hq : (n-p)/m < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr hgap
  refine ⟨p,hp,hpn,?_⟩
  rcases Nat.eq_zero_or_pos ((n-p)/m) with he | hpos
  · rw [he]
    exact ⟨0,rfl⟩
  · have he : (n-p)/m=1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hq) hpos
    rw [he]
    exact ⟨1,rfl⟩

/-- Remaining prime windows of width three. -/
def H1 : Prop := ∀ n : ℕ, 12 < n →
  ¬ IsSquare ((n-2)/3) → ¬ IsSquare (((n-2)/3)-1) →
  (∀ p : ℕ, p.Prime → p < n → 3 ≤ n-p) →
  ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare ((n-p)/3)

/-- Remaining prime windows of every greater width. -/
def H2 : Prop := ∀ m n : ℕ, 4 ≤ m → 4*m < n →
  ¬ IsSquare ((n-2)/m) → ¬ IsSquare (((n-2)/m)-1) →
  (∀ p : ℕ, p.Prime → p < n → m ≤ n-p) →
  ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare ((n-p)/m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238732.main := by
  intro h3 hbig m n hm hn
  by_cases hwidth : n ≤ 4*m
  · exact witness_for_large_width hm hn hwidth
  by_cases hs : IsSquare ((n-2)/m)
  · exact ⟨2,by decide,hn,hs⟩
  have hpos : 0 < (n-2)/m := by
    rcases Nat.eq_zero_or_pos ((n-2)/m) with he | hpos
    · rw [he] at hs
      exact False.elim (hs ⟨0,rfl⟩)
    · exact hpos
  by_cases ht : IsSquare (((n-2)/m)-1)
  · obtain ⟨t,ht⟩ := ht
    have hq : (n-2)/m=t^2+1 := by
      calc
        _ = ((n-2)/m)-1+1 := (Nat.sub_add_cancel hpos).symm
        _ = _ := by rw [ht,pow_two]
    exact witness_in_next_band hm hn hq
  by_cases hw : ∃ p : ℕ, p.Prime ∧ p < n ∧ n - p < m
  · obtain ⟨p,hp,hpn,hp'⟩ := hw
    have hzero : (n-p)/m=0 := Nat.div_eq_of_lt hp'
    refine ⟨p,hp,hpn,?_⟩
    rw [hzero]
    exact ⟨0,rfl⟩
  have hw' : ∀ p : ℕ, p.Prime → p < n → m ≤ n-p := by
    intro p hp hl
    by_contra! he
    exact hw ⟨p,hp,hl,he⟩
  rcases (show m=3 ∨ 4 ≤ m by omega) with rfl | hb
  · exact h3 n (by omega) hs ht hw'
  · exact hbig m n hb (by omega) hs ht hw'

end OMA.R_oeis_a238732_R1
