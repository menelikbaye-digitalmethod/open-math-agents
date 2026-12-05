import OMAStatements.S_oeis_a239067
import Mathlib

def OMA.A239067.okq (r a0 a1 a2 b0 b1 b2 : ℕ) : Bool :=
  !((2*a0+r)^2+(2*a1+r)^2+(2*a2+r)^2 == (2*b0+r)^2+(2*b1+r)^2+(2*b2+r)^2 &&
    (2*a0+r)^4+(2*a1+r)^4+(2*a2+r)^4 == (2*b0+r)^4+(2*b1+r)^4+(2*b2+r)^4) ||
    (a0 == b0 && a1 == b1 && a2 == b2)

def OMA.A239067.chkq : Bool :=
  (List.range 2).all fun r => (List.range 8).all fun a0 => (List.range (a0+1)).all fun a1 =>
  (List.range (a1+1)).all fun a2 => (List.range 8).all fun b0 => (List.range (b0+1)).all fun b1 =>
  (List.range (b1+1)).all fun b2 => OMA.A239067.okq r a0 a1 a2 b0 b1 b2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.A239067.chkq_eq : OMA.A239067.chkq = true := by decide

theorem OMA.A239067.fin (r a0 a1 a2 b0 b1 b2 : ℕ) (hr : r < 2) (ha0 : a0 < 8) (ha1 : a1 ≤ a0)
    (ha2 : a2 ≤ a1) (hb0 : b0 < 8) (hb1 : b1 ≤ b0) (hb2 : b2 ≤ b1)
    (hq2 : (2*a0+r)^2+(2*a1+r)^2+(2*a2+r)^2 = (2*b0+r)^2+(2*b1+r)^2+(2*b2+r)^2)
    (hq4 : (2*a0+r)^4+(2*a1+r)^4+(2*a2+r)^4 = (2*b0+r)^4+(2*b1+r)^4+(2*b2+r)^4) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  have h := OMA.A239067.chkq_eq
  simp only [OMA.A239067.chkq, List.all_eq_true, List.mem_range] at h
  have := h r hr a0 ha0 a1 (by omega) a2 (by omega) b0 hb0 b1 (by omega) b2 (by omega)
  simp only [OMA.A239067.okq, hq2, hq4, beq_self_eq_true, Bool.and_self, Bool.not_true,
    Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a239067.main := by
  intro x y hx hs
  obtain ⟨hmx, hmy, hpx, hpy, hne, h1, h2, h3, h4, h5⟩ := hx
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs
  by_contra hlt
  simp only [not_or, not_le] at hlt
  obtain ⟨hx5, hy5⟩ := hlt
  have mx : ∀ i j : Fin 6, i ≤ j → x i ≤ x j := fun i j h => hmx h
  have my : ∀ i j : Fin 6, i ≤ j → y i ≤ y j := fun i j h => hmy h
  have x01 := mx 0 1 (by decide); have x12 := mx 1 2 (by decide); have x23 := mx 2 3 (by decide)
  have x34 := mx 3 4 (by decide); have x45 := mx 4 5 (by decide)
  have y01 := my 0 1 (by decide); have y12 := my 1 2 (by decide); have y23 := my 2 3 (by decide)
  have y34 := my 3 4 (by decide); have y45 := my 4 5 (by decide)
  have px0 := hpx 0; have py0 := hpy 0
  obtain ⟨S, hS⟩ : ∃ S, x 0 + x 5 = S := ⟨_, rfl⟩
  unfold OMA.S_oeis_a239067.psum at h2 h4
  have h2' : ((x 0 : ℤ) ^ 2 + (x 1 : ℤ) ^ 2 + (x 2 : ℤ) ^ 2 + (x 3 : ℤ) ^ 2 + (x 4 : ℤ) ^ 2 + (x 5 : ℤ) ^ 2)
      = (y 0 : ℤ) ^ 2 + (y 1 : ℤ) ^ 2 + (y 2 : ℤ) ^ 2 + (y 3 : ℤ) ^ 2 + (y 4 : ℤ) ^ 2 + (y 5 : ℤ) ^ 2 := by
    exact_mod_cast h2
  have h4' : ((x 0 : ℤ) ^ 4 + (x 1 : ℤ) ^ 4 + (x 2 : ℤ) ^ 4 + (x 3 : ℤ) ^ 4 + (x 4 : ℤ) ^ 4 + (x 5 : ℤ) ^ 4)
      = (y 0 : ℤ) ^ 4 + (y 1 : ℤ) ^ 4 + (y 2 : ℤ) ^ 4 + (y 3 : ℤ) ^ 4 + (y 4 : ℤ) ^ 4 + (y 5 : ℤ) ^ 4 := by
    exact_mod_cast h4
  have ex5 : (x 5 : ℤ) = S - x 0 := by omega
  have ex4 : (x 4 : ℤ) = S - x 1 := by omega
  have ex3 : (x 3 : ℤ) = S - x 2 := by omega
  have ey5 : (y 5 : ℤ) = S - y 0 := by omega
  have ey4 : (y 4 : ℤ) = S - y 1 := by omega
  have ey3 : (y 3 : ℤ) = S - y 2 := by omega
  rw [ex5, ex4, ex3, ey5, ey4, ey3] at h2' h4'
  set r := S % 2 with hr
  have hu0 : x 5 - x 0 = 2 * ((x 5 - x 0) / 2) + r := by omega
  have hu1 : x 4 - x 1 = 2 * ((x 4 - x 1) / 2) + r := by omega
  have hu2 : x 3 - x 2 = 2 * ((x 3 - x 2) / 2) + r := by omega
  have hv0 : y 5 - y 0 = 2 * ((y 5 - y 0) / 2) + r := by omega
  have hv1 : y 4 - y 1 = 2 * ((y 4 - y 1) / 2) + r := by omega
  have hv2 : y 3 - y 2 = 2 * ((y 3 - y 2) / 2) + r := by omega
  have Z := And.intro (mx 0 5 (by decide)) (And.intro (mx 1 4 (by decide)) (And.intro (mx 2 3 (by decide))
    (And.intro (my 0 5 (by decide)) (And.intro (my 1 4 (by decide)) (my 2 3 (by decide))))))
  obtain ⟨z0, z1, z2, w0, w1, w2⟩ := Z
  have q2 : (x 5 - x 0) ^ 2 + (x 4 - x 1) ^ 2 + (x 3 - x 2) ^ 2
      = (y 5 - y 0) ^ 2 + (y 4 - y 1) ^ 2 + (y 3 - y 2) ^ 2 := by
    zify [z0, z1, z2, w0, w1, w2]
    rw [ex5, ex4, ex3, ey5, ey4, ey3]
    linear_combination 2 * h2'
  have q4 : (x 5 - x 0) ^ 4 + (x 4 - x 1) ^ 4 + (x 3 - x 2) ^ 4
      = (y 5 - y 0) ^ 4 + (y 4 - y 1) ^ 4 + (y 3 - y 2) ^ 4 := by
    zify [z0, z1, z2, w0, w1, w2]
    rw [ex5, ex4, ex3, ey5, ey4, ey3]
    linear_combination 8 * h4' - 12 * (S : ℤ) ^ 2 * h2'
  rw [hu0, hu1, hu2, hv0, hv1, hv2] at q2 q4
  obtain ⟨k0, k1, k2⟩ := OMA.A239067.fin r ((x 5 - x 0) / 2) ((x 4 - x 1) / 2) ((x 3 - x 2) / 2)
    ((y 5 - y 0) / 2) ((y 4 - y 1) / 2) ((y 3 - y 2) / 2) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) q2 q4
  apply hne
  funext i
  fin_cases i <;> simp <;> omega
