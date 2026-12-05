import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R3
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5): shorter version of the proof below.

-- uses note #215142
-- uses note #215186
-- uses note #215246

/-
This file registers @nocluetoday's complete proof offered in desk notes
#215142, #215186 and #215246 (2026-11-28), linked from the author's
merged reduction https://github.com/lefttosolve2/open-math-agents/pull/44254.
The three published blocks are concatenated without changing proof bodies.
It formalizes the negative-base prime case of W. Ljunggren (1943),
Norsk Mat. Tidsskr. 25, 17–20; it does not prove a uniform bound in Erdős 1052.
The only additions are the registered import, this attribution and the final wrapper.
-/

/-! The negative-base square equation for odd prime bases, via Pell sequences. -/

namespace OMA.PrimeBase

variable {p : ℕ}

abbrev X (hp : 0 < p) (k : ℕ) := Pell.xn (a := 2 * p + 1) (by omega) k
abbrev Y (hp : 0 < p) (k : ℕ) := Pell.yn (a := 2 * p + 1) (by omega) k
def U (hp : 0 < p) (k : ℕ) := X hp k + 2 * p * Y hp k
def V (hp : 0 < p) (k : ℕ) := X hp k + 2 * (p + 1) * Y hp k

lemma disc (p : ℕ) : (2 * p + 1) * (2 * p + 1) - 1 = 4 * p * (p + 1) := by
  have : (2 * p + 1) * (2 * p + 1) = 4 * p * (p + 1) + 1 := by ring
  omega

lemma norm (hp : 0 < p) (k : ℕ) :
    X hp k ^ 2 = 1 + 4 * p * (p + 1) * Y hp k ^ 2 := by
  have h := Pell.pell_eq (a := 2 * p + 1) (by omega) k
  change X hp k * X hp k - ((2*p+1)*(2*p+1)-1)*Y hp k*Y hp k = 1 at h
  rw [disc, mul_assoc (4*p*(p+1)), ← sq, ← sq] at h
  omega

lemma succ_X (hp : 0 < p) (k : ℕ) :
    X hp (k+1) = X hp k*(2*p+1) + 4*p*(p+1)*Y hp k := by
  rw [X, Pell.xn_succ]
  change _ + ((2*p+1)*(2*p+1)-1)*_ = _
  rw [disc]

lemma succ_Y (hp : 0 < p) (k : ℕ) :
    Y hp (k+1) = X hp k + Y hp k*(2*p+1) := Pell.yn_succ _ _

lemma add_X (hp : 0 < p) (i j : ℕ) :
    X hp (i+j) = X hp i*X hp j + 4*p*(p+1)*Y hp i*Y hp j := by
  rw [X, Pell.xn_add]
  change _ + ((2*p+1)*(2*p+1)-1)*_*_ = _
  rw [disc]

lemma add_Y (hp : 0 < p) (i j : ℕ) :
    Y hp (i+j) = X hp i*Y hp j + Y hp i*X hp j := Pell.yn_add _ _ _

lemma succ_U (hp : 0 < p) (k : ℕ) :
    U hp (k+1) = (2*p+1)*U hp k + 2*p*V hp k := by
  simp only [U,V,succ_X,succ_Y]; ring

lemma succ_V (hp : 0 < p) (k : ℕ) :
    V hp (k+1) = 2*(p+1)*U hp k + (2*p+1)*V hp k := by
  simp only [U,V,succ_X,succ_Y]; ring

lemma even_X (hp : 0 < p) (k : ℕ) :
    X hp (2*k) = 1 + 2*(4*p*(p+1))*Y hp k^2 := by
  rw [two_mul, add_X]
  nlinarith only [norm hp k]

lemma odd_X (hp : 0 < p) (k : ℕ) :
    X hp (2*k+1) = 1 + 2*p*V hp k^2 := by
  rw [succ_X, two_mul k, add_X, add_Y, V]
  nlinarith only [norm hp k]

lemma odd_Y (hp : 0 < p) (k : ℕ) :
    Y hp (2*k+1) = U hp k * V hp k := by
  rw [succ_Y, two_mul k, add_X, add_Y, U, V]; ring

lemma shift_V (hp : 0 < p) (k j : ℕ) :
    V hp (k+j) = V hp k * X hp j +
      (2*(p+1)*X hp k + 4*p*(p+1)*Y hp k)*Y hp j := by
  simp only [V, add_X, add_Y]; ring

lemma index_dvd (hp : 0 < p) (i t : ℕ) :
    V hp i ∣ V hp (i + (2*i+1)*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, shift_V, odd_Y]
    exact dvd_add (dvd_mul_of_dvd_left ih _)
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
lemma odd_solution_index (hp : 0 < p) {u v : ℕ} (hv : Odd v)
    (hn : (p+1)*u^2 = 1+p*v^2) : ∃ k, v = V hp k := by
  have hdisc : (1+2*p*v^2)^2 = 1+4*p*(p+1)*(u*v)^2 := by
    nlinarith only [congrArg (fun z : ℕ => 4*p*v^2*z) hn]
  have hPell : (1+2*p*v^2)*(1+2*p*v^2) -
      ((2*p+1)*(2*p+1)-1)*(u*v)*(u*v) = 1 := by
    rw [disc, mul_assoc (4*p*(p+1)), ← sq, ← sq]
    omega
  obtain ⟨j, hj, _⟩ := Pell.eq_pell (a := 2*p+1) (by omega) hPell
  change 1+2*p*v^2 = X hp j at hj
  by_cases hjo : j % 2 = 1
  · refine ⟨j/2, ?_⟩
    have hj' : j = 2*(j/2)+1 := by omega
    conv_rhs at hj => rw [hj']
    rw [odd_X] at hj
    have he := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*p) (Nat.add_left_cancel hj)
    nlinarith only [he]
  · have hj' : j = 2*(j/2) := by omega
    conv_rhs at hj => rw [hj']
    rw [even_X] at hj
    have hmul : 2*p*v^2 = 2*p*(4*(p+1)*Y hp (j/2)^2) := by
      nlinarith only [hj]
    have hv2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*p) hmul
    have heven : Even (v^2) := by
      rw [hv2]
      exact (show Even 4 by decide).mul_right _ |>.mul_right _
    have hodd := Nat.odd_iff.mp (show Odd (v^2) from hv.pow)
    have hev := Nat.even_iff.mp heven
    omega

lemma mod_p (hp : 0 < p) (k : ℕ) :
    (U hp k : ZMod p) = 1 ∧ (V hp k : ZMod p) = 2*(k : ZMod p)+1 := by
  induction k with
  | zero => simp [U,V,X,Y]
  | succ k ih =>
    rw [succ_U, succ_V]
    push_cast
    simp [ih.1, ih.2]
    ring

lemma mod_square (hp : 0 < p) (k : ℕ) :
    3*(U hp k : ZMod (p^2)) = 3+6*p*k*(k+1) ∧
    3*(V hp k : ZMod (p^2)) = (2*k+1)*(3+2*p*k*(k+1)) := by
  have hz : (p : ZMod (p^2))^2 = 0 := by
    exact_mod_cast (ZMod.natCast_self (p^2))
  induction k with
  | zero => simp [U,V,X,Y]
  | succ k ih =>
    rw [succ_U,succ_V]
    push_cast
    exact ⟨by linear_combination (2*p+1)*ih.1 + 2*p*ih.2 + 8*k*(k+1)*(k+2)*hz,
      by linear_combination 2*(p+1)*ih.1 + (2*p+1)*ih.2 + 8*k*(k+1)*(k+2)*hz⟩
lemma index_obstruction {p : ℕ} (hp : p.Prime) (hpodd : 2 < p) :
    let i := (p-1)/2
    p < V hp.pos i ∧ ¬p^2 ∣ V hp.pos i := by
  intro i
  have hodd := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left (by omega))
  have hi : 2*i+1 = p := by dsimp [i]; omega
  have hip : 0 < i := by omega
  constructor
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hip.ne'
    rw [hj,succ_V]
    have hv : 1 ≤ V hp.pos j := by
      have h := Pell.x_pos (a := 2*p+1) (by omega) j
      change 0 < X hp.pos j at h
      dsimp [V]
      omega
    have hmul := Nat.mul_le_mul_left (2*p+1) hv
    omega
  · by_cases hp3 : p = 3
    · subst hp3
      change ¬9 ∣ 15
      decide
    · intro hd
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have hmod := (mod_square hp.pos i).2
      have hidx : 2*(i : ZMod (p^2))+1 = p := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
          congrArg (fun x : ℕ => (x : ZMod (p^2))) hi
      rw [hz, mul_zero, hidx] at hmod
      have hzp : (p : ZMod (p^2))^2 = 0 := by
        exact_mod_cast (ZMod.natCast_self (p^2))
      have h3 : (3*p : ZMod (p^2)) = 0 := by
        linear_combination -hmod - 2*(i:ZMod (p^2))*(i+1)*hzp
      have hd' : p^2 ∣ 3*p := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast h3)
      rw [sq] at hd'
      have h3d : p ∣ 3 := Nat.dvd_of_mul_dvd_mul_right hp.pos hd'
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3d)

lemma no_square_prime_base (p l y : ℕ) (hp : p.Prime) (hpp : 2 < p)
    (hl : l.Prime) (hlbig : 3 < l) : 1+p^l ≠ (p+1)*y^2 := by
  intro heq
  let m := (l-1)/2
  have hlodd := Nat.odd_iff.mp (hl.eq_two_or_odd'.resolve_left (by omega))
  have hex : l = 2*m+1 := by dsimp [m]; omega
  have hpow : p^l = p*(p^m)^2 := by rw [hex]; ring
  have hpOdd := hp.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨j,hj⟩ := odd_solution_index hp.pos (show Odd (p^m) from hpOdd.pow)
    (by rw [← hpow]; exact heq.symm)
  have hpV : p ∣ V hp.pos j := hj ▸ dvd_pow_self p (by omega)
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hpV
  rw [(mod_p hp.pos j).2] at hzero
  have hd : p ∣ 2*j+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast hzero)
  let i := (p-1)/2
  have hindex : 2*i+1 = p := by dsimp [i]; have := Nat.odd_iff.mp hpOdd; omega
  obtain ⟨u,hu⟩ := hd
  have huOdd : Odd u := (Nat.odd_mul.mp (hu ▸ (show Odd (2*j+1) from ⟨_,rfl⟩))).2
  obtain ⟨t,rt⟩ := huOdd
  have hind : j = i + (2*i+1)*t := by
    rw [hindex]
    rw [rt, Nat.mul_add, mul_one] at hu
    nlinarith only [hu, hindex]
  have hdiv := index_dvd hp.pos i t
  rw [← hind, ← hj] at hdiv
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  obtain ⟨hlt, hn2⟩ := index_obstruction hp hpp
  change p < V hp.pos i at hlt
  change ¬ p^2 ∣ V hp.pos i at hn2
  rw [ha] at hlt hn2
  exact hn2 (pow_dvd_pow p (by by_contra! h; interval_cases a <;> simp_all))

end OMA.PrimeBase

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R3.H1 := by
  exact OMA.PrimeBase.no_square_prime_base
