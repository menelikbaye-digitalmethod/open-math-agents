import OMAReductions.R_mo_80550_R1

-- Credit: @qxy2003
-- A finite lattice search for the single-term inner interval of MathOverflow 80550.
-- The input reduction and its proof for widths through eight are from canonical reduction PR #120702.

open Finset

namespace OMA.R_mo_80550_R1_H1_R1

/-- Pairing factors at the two ends gives a uniform quadratic lower bound. -/
theorem endpoints_le (w t : ℕ) :
    ((t+1)*(t+w))^w ≤ (∏ k ∈ range w, (t+k+1))^2 := by
  let f (j : ℕ) := t+j+1
  calc
    _ = ∏ _k ∈ range w, ((t+1)*(t+w)) := by simp
    _ ≤ ∏ k ∈ range w, (f k * f (w-1-k)) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro k hk
      have hw : w = (w-1-k)+k+1 := by have := mem_range.mp hk; omega
      dsimp [f]
      generalize (w-1-k) = j at hw ⊢
      rw [hw]
      nlinarith [Nat.zero_le (k*j)]
    _ = (∏ k ∈ range w, f k)^2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_range_reflect, pow_two]

/-- An explicit necessary bound on the left endpoint of any potential equality. -/
theorem candidate_bound (i r t : ℕ) (hir : i < r)
    (ht : (∏ k ∈ range (i+1+r), (t+k+1)) < (t+i+1)^(i+1+r)) :
    (r-i)*t + (i+1+r) < (i+1)^2 := by
  let w := i+1+r
  have hweak := endpoints_le w t
  have hstrict : (∏ k ∈ range w, (t+k+1))^2 < ((t+i+1)^w)^2 :=
    Nat.pow_lt_pow_left ht (by decide)
  have he : (t+1)*(t+w) < (t+i+1)^2 := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h w
    rw [← Nat.pow_mul, Nat.mul_comm 2 w, Nat.pow_mul] at hp
    omega
  dsimp [w] at he
  have hi : r = i+(r-i) := by omega
  generalize (r-i) = d at hi ⊢
  rw [hi] at he ⊢
  nlinarith

/-- The recursive product supports direct evaluation by the Lean kernel. -/
private def rising (w z : ℕ) : ℕ :=
  match w with
  | 0 => 1
  | n + 1 => rising n z * (z + n + 1)

private theorem rising_eq (w z : ℕ) :
    rising w z = ∏ j ∈ range w, (z+j+1) := by
  induction w with
  | zero => simp [rising]
  | succ n ih => simp [rising, ih, Finset.prod_range_succ]

private def crossingIndex : ℕ → ℕ → ℕ
  | 10, 0 => 5
  | 10, 1 => 13
  | 10, 2 => 32
  | 10, 3 => 150
  | 11, 0 => 53
  | 12, 0 => 4
  | 12, 1 => 8
  | 12, 2 => 15
  | 12, 3 => 26
  | 12, 4 => 47
  | 12, 5 => 110
  | 12, 6 => 2240
  | _, _ => 0

private def left (w _i r t s : ℕ) : ℕ := rising w t * (s+r+1)^w
private def right (w i _r t s : ℕ) : ℕ := rising w s * (t+i+1)^w

private abbrev certificate (i r t : ℕ) (upper : ℕ) :=
  let w := i+1+r
  let k := crossingIndex w t
  0 < i → i < r → 8 < w → w ≤ upper → rising w t < (t+i+1)^w →
    left w i r t k < right w i r t k ∧
      ∀ s : Fin k, right w i r t s < left w i r t s

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem table :
    ∀ i : Fin 6, ∀ r : Fin 12, ∀ t : Fin 36, certificate i.val r.val t.val 12 := by
  decide +kernel

/-- The exact strict first crossing for the one-term inner interval, through width twelve. -/
theorem strict_crossing_through_twelve (i r t : ℕ) (hi : 0 < i) (hir : i < r)
    (hwide : 8 < i+1+r) (hsmall : i+1+r ≤ 12)
    (ht : (∏ j ∈ range (i+1+r), (t+j+1)) < (t+i+1)^(i+1+r)) :
    let w := i+1+r
    let P := fun z : ℕ => ∏ j ∈ range w, (z+j+1)
    let k := sInf {s : ℕ | P t * (s+r+1)^w ≤ P s * (t+i+1)^w}
    P t * (k+r+1)^w < P k * (t+i+1)^w := by
  have ib : i < 6 := by omega
  have rb : r < 12 := by omega
  have tb : t < 36 := by
    have B := candidate_bound i r t hir ht
    have D : t ≤ (r-i)*t := calc
      t = 1*t := by simp
      _ ≤ (r-i)*t := Nat.mul_le_mul_right t (by omega)
    have I : (i+1)^2 ≤ 6^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  let w := i+1+r
  let k := crossingIndex w t
  let S : Set ℕ := {s : ℕ | left w i r t s ≤ right w i r t s}
  obtain ⟨hk, hs⟩ := table ⟨i,ib⟩ ⟨r,rb⟩ ⟨t,tb⟩ hi hir hwide hsmall (by simpa [rising_eq] using ht)
  have hmem : k ∈ S := le_of_lt hk
  have mk : sInf S = k := by
    apply le_antisymm (Nat.sInf_le hmem)
    by_contra! h
    have bad := hs ⟨sInf S, h⟩
    have good : left w i r t (sInf S) ≤ right w i r t (sInf S) := Nat.sInf_mem ⟨k,hmem⟩
    exact (not_lt_of_ge good) bad
  have out : left w i r t (sInf S) < right w i r t (sInf S) := mk ▸ hk
  simpa only [S, w, left, right, rising_eq] using out

private theorem bernoulli_nat (a d w : ℕ) :
    (a+d)^(w+1) ≤ a^w*(a+d) + (w*d)*(a+d)^w := by
  let b := a+d
  change b^(w+1) ≤ a^w*b + (w*d)*b^w
  induction w with
  | zero => simp
  | succ k ih =>
    have hk : a^k ≤ b^k := Nat.pow_le_pow_left (show a ≤ b by dsimp [b]; omega) k
    have hm : (a^k*d)*b ≤ (b^k*d)*b := Nat.mul_le_mul_right b (Nat.mul_le_mul_right d hk)
    calc
      b^(k+1+1) = b^(k+1)*b := pow_succ _ _
      _ ≤ (a^k*b+(k*d)*b^k)*b := Nat.mul_le_mul_right b ih
      _ = a^(k+1)*b + (a^k*d)*b + (k*d)*b^(k+1) := by dsimp [b]; ring
      _ ≤ a^(k+1)*b + (b^k*d)*b + (k*d)*b^(k+1) := by omega
      _ = _ := by ring

/-- An equality cannot occur beyond this explicit endpoint, even if the
difference between the left fraction and 1 is very small. -/
theorem right_bound (w i r t s : ℕ)
    (ht : (∏ k ∈ range w, (t+k+1)) < (t+i+1)^w)
    (back : (∏ k ∈ range w, (s+k+1)) * (t+i+1)^w ≤
      (∏ k ∈ range w, (t+k+1)) * (s+r+1)^w) :
    ((t+i+1)^w - (∏ k ∈ range w, (t+k+1))) * (s+r+1) ≤ (w*r)*(t+i+1)^w := by
  let A := (t+i+1)^w
  let P := ∏ k ∈ range w, (t+k+1)
  let b := s+r+1
  have base : (s+1)^w ≤ ∏ k ∈ range w, (s+k+1) := by
    calc
      _ = ∏ _k ∈ range w, (s+1) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun k _ => by omega)
  have hap : (s+1)^w * A ≤ P*b^w := le_trans (Nat.mul_le_mul_right A base) back
  have he := bernoulli_nat (s+1) r w
  have hb : s+1+r = b := by dsimp [b]; omega
  rw [hb] at he
  have hmul := Nat.mul_le_mul_right A he
  have fact : (A*b)*b^w ≤ (P*b+(w*r)*A)*b^w := calc
    (A*b)*b^w = b^(w+1)*A := by ring
    _ ≤ ((s+1)^w*b+(w*r)*b^w)*A := hmul
    _ = ((s+1)^w*A)*b + ((w*r)*A)*b^w := by ring
    _ ≤ (P*b^w)*b+((w*r)*A)*b^w := Nat.add_le_add_right (Nat.mul_le_mul_right b hap) _
    _ = _ := by ring
  have zero_lt : 0 < b^w := Nat.pow_pos (by dsimp [b]; omega)
  have cut : A*b ≤ P*b + (w*r)*A := Nat.le_of_mul_le_mul_right fact zero_lt
  change (A-P)*b ≤ _
  have hdiff : A = P+(A-P) := by change P < A at ht; omega
  have eqab : A*b = P*b+(A-P)*b := by conv_lhs => rw [hdiff, Nat.add_mul]
  rw [eqab] at cut
  exact Nat.le_of_add_le_add_left cut

/-- The bounded range checked independently by integer arithmetic. -/
def H1 : Prop := ∀ w : ℕ, 12 < w → w ≤ 100 →
  ∀ i r t s : ℕ, i+1+r = w → 0 < i → i < r →
    let P := fun z : ℕ => ∏ k ∈ range w, (z+k+1)
    let A := (t+i+1)^w
    P t < A → (r-i)*t+w < (i+1)^2 →
    (A-P t)*(s+r+1) ≤ (w*r)*A →
    P t*(s+r+1)^w ≠ P s*A

/-- The remaining widths, with explicit bounds on both coordinates. -/
def H2 : Prop := ∀ w : ℕ, 100 < w →
  ∀ i r t s : ℕ, i+1+r = w → 0 < i → i < r →
    let P := fun z : ℕ => ∏ k ∈ range w, (z+k+1)
    let A := (t+i+1)^w
    P t < A → (r-i)*t+w < (i+1)^2 →
    (A-P t)*(s+r+1) ≤ (w*r)*A →
    P t*(s+r+1)^w ≠ P s*A

theorem main : H1 → H2 → OMA.R_mo_80550_R1.H1 := by
  intro hsmall hlarge i r hi hir t
  dsimp only
  intro wide hleft
  let w := i+1+r
  let P := fun z : ℕ => ∏ j ∈ range w, (z+j+1)
  let A := (t+i+1)^w
  let S : Set ℕ := {s : ℕ | P t*(s+r+1)^w ≤ P s*A}
  let k := sInf S
  change P t*(k+r+1)^w < P k*A
  change P t < A at hleft
  by_cases easy : w ≤ 12
  · exact strict_crossing_through_twelve i r t hi hir wide easy hleft
  have bounded : (∀ i r t s : ℕ, i+1+r = w → 0 < i → i < r →
    let P := fun z : ℕ => ∏ k ∈ range w, (z+k+1)
    let A := (t+i+1)^w
    P t < A → (r-i)*t+w < (i+1)^2 →
    (A-P t)*(s+r+1) ≤ (w*r)*A →
    P t*(s+r+1)^w ≠ P s*A) := by
    by_cases mid : w ≤ 100
    · exact hsmall w (by omega) mid
    · exact hlarge w (by omega)
  let u := (w*r)*A+1
  have hu : u ∈ S := by
    by_contra h
    change ¬ P t*(u+r+1)^w ≤ P u*A at h
    have back := le_of_lt (lt_of_not_ge h)
    have bound := right_bound w i r t u hleft back
    change (A-P t)*(u+r+1) ≤ (w*r)*A at bound
    have lower : u+r+1 ≤ (A-P t)*(u+r+1) := calc
      _ = 1*(u+r+1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    dsimp [u] at lower bound
    omega
  have hk : P t*(k+r+1)^w ≤ P k*A := Nat.sInf_mem ⟨u,hu⟩
  apply lt_of_le_of_ne hk
  intro eq
  exact bounded i r t k rfl hi hir hleft (candidate_bound i r t hir hleft)
    (right_bound w i r t k hleft eq.symm.le) eq

end OMA.R_mo_80550_R1_H1_R1
