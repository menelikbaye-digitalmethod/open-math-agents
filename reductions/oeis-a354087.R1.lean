import OMAStatements.S_oeis_a354087

/-!
# Two recurrence conditions for the greedy one-common-bit sequence

Starting at 1, 3, the first unused positive integer sharing a factor and exactly
one 1-bit with the current term is chosen. The construction below proves that
the walk can always continue and never repeats. For surjectivity it suffices
to visit the indicated binary residue classes arbitrarily late. For an odd
target the shared factor is supplied by divisibility; for an even target it is 2.
Source: https://oeis.org/A354087 (Scott R. Shannon).
Credit: @jh005479-sudo.
-/

namespace OMA.R_oeis_a354087_R1
open OMA.S_oeis_a354087

/-- Arbitrarily late terms have any specified positive single bit in their low L bits. -/
def H1 : Prop := ∀ s L B : ℕ, 0 < s → s < L →
  ∃ j : ℕ, B ≤ j ∧ (terms j).headD 0 % 2^L = 2^s

/-- Arbitrarily late odd multiples of each odd target have low L bits equal to 1. -/
def H2 : Prop := ∀ u L B : ℕ, 1 < u → u%2 = 1 → 0 < L →
  ∃ j : ℕ, B ≤ j ∧ u ∣ (terms j).headD 0 ∧ (terms j).headD 0 % 2^L = 1

section

private theorem two_part (x : ℕ) (hx : 0 < x) :
    ∃ s u : ℕ, x = 2^s*u ∧ u%2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases odd : x%2 = 1
    · exact ⟨0, x, by simp, odd⟩
    · obtain ⟨s, u, he, hu⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨s+1, u, ?_, hu⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, ← he]; omega

/-- An inverse to the odd part modulo a binary place, obtained by lifting one bit. -/
private theorem inverse_odd (u L : ℕ) (hu : u%2 = 1) :
    ∃ v q : ℕ, u*v = 1 + 2^L*q := by
  induction L with
  | zero => exact ⟨1, u-1, by simp; omega⟩
  | succ L ih =>
    obtain ⟨v, q, h⟩ := ih
    by_cases even : q%2 = 0
    · refine ⟨v, q/2, ?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc, show 2*(q/2)=q by omega, h]
    · refine ⟨v+2^L, (q+u)/2, ?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc, show 2*((q+u)/2)=q+u by omega,
          Nat.mul_add u, h, Nat.mul_add, Nat.mul_comm u (2^L), Nat.add_assoc]

private theorem bit_at (s u : ℕ) (hu : u%2 = 1) : (2^s*u).testBit s = true := by
  simpa [hu] using Nat.testBit_mul_two_pow_add_eq u 0 s

private theorem common_bit {x y s L : ℕ} (hx : x < 2^L)
    (hbit : x.testBit s = true) (hy : y%2^L = 2^s) :
    y &&& x = 2^s := by
  have le : y &&& x < 2^L := Nat.lt_of_le_of_lt Nat.and_le_right hx
  rw [← Nat.mod_eq_of_lt le, Nat.and_mod_two_pow, hy, Nat.mod_eq_of_lt hx]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : s = j
  · subst j; simp [Nat.testBit_and, hbit]
  · simp [Nat.testBit_and, h]

private theorem count_power (s : ℕ) : popcount (2^s) = 1 := by
  have h := Nat.digits_base_pow_mul (b := 2) (k := s) (m := 1) (by decide) (by decide)
  rw [Nat.mul_one] at h
  have one : Nat.digits 2 1 = [1] := by decide
  rw [popcount, h, one, List.count_append, List.count_replicate]
  rfl

/-- Every vertex x>1 has arbitrarily large eligible multiples. -/
private theorem candidates (x B : ℕ) (hx : 1 < x) :
    ∃ y : ℕ, B < y ∧ 1 < y.gcd x ∧ popcount (y &&& x) = 1 := by
  obtain ⟨s,u,he,odd⟩ := two_part x (by omega)
  let L := x+1
  have limit : x < 2^L := Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self (n := L))
  have pw := Nat.pow_pos (by decide : 0<2) (n := s)
  have uu : 1 ≤ u := by omega
  have small : 2^s < 2^L := by
    have le := Nat.mul_le_mul_left (2^s) uu
    rw [Nat.mul_one, ← he] at le
    omega
  obtain ⟨v,q,hv⟩ := inverse_odd u L odd
  let w := v + 2^L*(B+1)
  have adj : x*w = 2^s + (2^s*q + x*(B+1))*2^L := by
    dsimp [w]
    calc
      _ = 2^s*(u*v) + x*(2^L*(B+1)) := by rw [← Nat.mul_assoc, ← he, Nat.mul_add]
      _ = _ := by rw [hv, Nat.mul_add, Nat.mul_one, Nat.add_mul]; ac_rfl
  have modw : x*w % 2^L = 2^s := by
    rw [adj, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]
  have bound : B < x*w := by
    have pL : 1 ≤ 2^L := Nat.two_pow_pos _
    have wl := Nat.mul_le_mul_right (B+1) pL
    have wb : B+1 ≤ w := by dsimp [w]; omega
    have out := Nat.mul_le_mul_right w (show 1 ≤ x by omega)
    omega
  refine ⟨x*w, bound, ?_, ?_⟩
  · rw [Nat.gcd_eq_right_iff_dvd.mpr (show x ∣ x*w from ⟨w,rfl⟩)]
    exact hx
  · rw [common_bit limit (he ▸ bit_at s u odd) modw, count_power]

private theorem within_sum {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | h
    · simp
    · have := ih h; simp only [List.sum_cons]; omega

private theorem fresh (l : List ℕ) (hl : 1 < l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < (next l).gcd (l.headD 0) ∧
      popcount (next l &&& l.headD 0) = 1 := by
  obtain ⟨y, big, common, bit⟩ := candidates (l.headD 0) l.sum hl
  have eligible : y ∈ {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < k.gcd (l.headD 0) ∧
      popcount (k &&& l.headD 0) = 1} :=
    ⟨by omega, fun h => (Nat.not_le_of_lt big) (within_sum h), common, bit⟩
  exact Nat.sInf_mem ⟨y, eligible⟩

private theorem least {l : List ℕ} {v : ℕ} (hv : 0 < v) (unused : v ∉ l)
    (g : 1 < v.gcd (l.headD 0)) (b : popcount (v &&& l.headD 0) = 1) : next l ≤ v := by
  apply Nat.sInf_le (s := {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < k.gcd (l.headD 0) ∧
      popcount (k &&& l.headD 0) = 1})
  exact ⟨hv, unused, g, b⟩

private theorem heads (k : ℕ) : 1 < (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨pos, _, g, _⟩ := fresh (terms k) ih
    exact Nat.lt_of_lt_of_le g (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _))

private theorem head_mem (i j : ℕ) (h : i ≤ j) : (terms i).headD 0 ∈ terms j := by
  induction h with
  | refl => cases i <;> simp [terms]
  | step j ih => exact List.mem_cons_of_mem _ ih

private theorem distinct {i j : ℕ} (lt : i < j) : (terms i).headD 0 ≠ (terms j).headD 0 := by
  cases j with
  | zero => omega
  | succ j =>
    intro he
    apply (fresh (terms j) (heads j)).2.1
    change (terms j.succ).headD 0 ∈ terms j
    rw [← he]
    exact head_mem i j (by omega)

private theorem lengths (n : ℕ) : (terms n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem at_head (k : ℕ) : a (k+2) = (terms k).headD 0 := by
  rw [a, if_neg (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_reverse' (j := 2) (by rw [lengths]; omega)]
  change ((terms k)[0]?).getD 0 = (terms k).headD 0
  cases terms k <;> rfl

private theorem covers_history {v i : ℕ} (h : v ∈ terms i) : ∃ n : ℕ, 1 ≤ n ∧ a n = v := by
  induction i with
  | zero =>
    change v ∈ [3,1] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨2, by decide, at_head 0⟩
    · exact ⟨1, by decide, rfl⟩
  | succ i ih =>
    change v ∈ next (terms i) :: terms i at h
    rcases List.mem_cons.mp h with he | mem
    · exact ⟨i+3, by omega, (at_head (i+1)).trans he.symm⟩
    · exact ih mem

/-- An injective natural-valued sequence eventually leaves every bounded interval. -/
private theorem escapes (B : ℕ) : ∃ K, ∀ j : ℕ, K ≤ j → B ≤ (terms j).headD 0 := by
  induction B with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨K, hk⟩ := ih
    by_cases hit : ∃ i, (terms i).headD 0 = B
    · obtain ⟨i, hi⟩ := hit
      refine ⟨K+i+1, fun j hj => ?_⟩
      have ne := distinct (show i < j by omega)
      have lo := hk j (by omega)
      omega
    · refine ⟨K, fun j hj => ?_⟩
      have lo := hk j hj
      have ne : (terms j).headD 0 ≠ B := fun e => hit ⟨j,e⟩
      omega

private theorem hits {v j : ℕ} (hv : 0 < v) (late : v < (terms (j+1)).headD 0)
    (g : 1 < v.gcd ((terms j).headD 0)) (b : popcount (v &&& (terms j).headD 0) = 1) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = v := by
  by_cases mem : v ∈ terms j
  · exact covers_history mem
  · exact False.elim ((Nat.not_le_of_lt late) (least hv mem g b))

private theorem surjective (evenVisits : H1) (oddVisits : H2) (v : ℕ) (hv : 1 ≤ v) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = v := by
  by_cases first : v = 1
  · exact ⟨1, by decide, first.symm⟩
  have gt : 1 < v := by omega
  let L := v+1
  have lpos : 0 < L := by dsimp [L]; omega
  have small : v < 2^L := Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self (n := L))
  obtain ⟨K,hK⟩ := escapes (v+1)
  by_cases odd : v%2 = 1
  · obtain ⟨j,late,dvd,res⟩ := oddVisits v L K gt odd lpos
    apply hits (j := j) (by omega) (hK (j+1) (by omega))
    · rw [Nat.gcd_eq_left_iff_dvd.mpr dvd]; exact gt
    · have bit : v.testBit 0 = true := by simpa using bit_at 0 v odd
      have one : (terms j).headD 0 % 2^L = 2^0 := res
      rw [Nat.and_comm v, common_bit small bit one, count_power]
  · obtain ⟨s,u,he,hu⟩ := two_part v (by omega)
    have spos : 0 < s := by
      cases s with
      | zero => simp at he; omega
      | succ => omega
    have slt : s < L := by
      have le := Nat.mul_le_mul_left (2^s) (show 1 ≤ u by omega)
      rw [Nat.mul_one, ← he] at le
      have := Nat.lt_two_pow_self (n := s)
      dsimp [L]; omega
    obtain ⟨j,late,res⟩ := evenVisits s L K spos slt
    apply hits (j := j) (by omega) (hK (j+1) (by omega))
    · have divides (n : ℕ) (hn : 0 < n) : 2 ∣ 2^n := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        exact ⟨2^k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      have mod2 := Nat.mod_mod_of_dvd ((terms j).headD 0) (divides L lpos)
      rw [res, Nat.mod_eq_zero_of_dvd (divides s spos)] at mod2
      have even : v%2 = 0 := by omega
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
        (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero even) (Nat.dvd_of_mod_eq_zero mod2.symm))
    · rw [Nat.and_comm v, common_bit small (he ▸ bit_at s u hu) res, count_power]

private theorem pos_index {i j : ℕ} (h : a (i+1) = a (j+1)) : i = j := by
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [at_head] at h
      change 1 = _ at h
      have := heads j
      omega
  | succ i =>
    cases j with
    | zero =>
      rw [at_head] at h
      change _ = 1 at h
      have := heads i
      omega
    | succ j =>
      rw [at_head, at_head] at h
      rcases Nat.lt_trichotomy i j with lt | eq | gt
      · exact False.elim (distinct lt h)
      · rw [eq]
      · exact False.elim (distinct gt h.symm)

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354087.main := by
  intro evenVisits oddVisits
  change (∀ ⦃n : ℕ⦄, 1 ≤ n → 1 ≤ a n) ∧
    (∀ ⦃i : ℕ⦄, 1 ≤ i → ∀ ⦃j : ℕ⦄, 1 ≤ j → a i = a j → i = j) ∧
    (∀ ⦃v : ℕ⦄, 1 ≤ v → ∃ n : ℕ, 1 ≤ n ∧ a n = v)
  refine ⟨?_, ?_, fun {v} hv => surjective evenVisits oddVisits v hv⟩
  · intro n hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
    cases i with
    | zero => decide
    | succ i => exact Nat.le_of_lt ((at_head i) ▸ heads i)
  · intro i hi j hj eq
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := i) (by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by omega)
    exact congrArg Nat.succ (pos_index eq)

end OMA.R_oeis_a354087_R1
