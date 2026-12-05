import OMAStatements.S_oeis_a173195
import Mathlib

open OMA.S_oeis_a173195

theorem P (n k : ℕ) : n.choose k % 2 = 1 ↔ k%2 ≤ n%2 ∧ (n/2).choose (k/2) % 2 = 1 := by
  rw [show n.choose k % 2 = _ from Choose.choose_modEq_choose_mod_mul_choose_div_nat]
  rcases n.mod_two_eq_zero_or_one with h | h <;> rcases k.mod_two_eq_zero_or_one with g | g <;> simp [h, g]

theorem Q {n k i j : ℕ} (hi : i < 2) (hj : j < 2) :
    (2*n+i).choose (2*k+j) % 2 = 1 ↔ j ≤ i ∧ n.choose k % 2 = 1 := by
  rw [P, show (2*n+i)/2 = n by omega, show (2*k+j)/2 = k by omega, show (2*n+i)%2 = i by omega, show (2*k+j)%2 = j by omega]

theorem N (u) (hu : 0 < u) : (4*u).choose u % 2 ≠ 1 := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hh
    obtain ⟨h1,h⟩ := (P _ _).1 hh
    rw [show 4*u/2 = 4*(u/2) by omega] at h
    exact ih _ (by omega) (by omega) h

theorem D (t u) (hu : 0 < u) : binomialOdd (2^t*u) ↔ binomialOdd u := by
  induction t with
  | zero => simp
  | succ t ih =>
    unfold binomialOdd at *
    have := Nat.mul_pos (Nat.two_pow_pos t) hu
    rw [pow_succ, mul_comm _ 2, mul_assoc, show 4*(2*(2^t*u))-1 = 2*(4*(2^t*u)-1)+1 by omega,
      show 2*(2^t*u) = 2*(2^t*u)+0 from rfl]
    simp (disch := omega) only [Q, zero_le, true_and, ih]

theorem O (m) (hm : m % 2 = 1) : binomialOdd m ↔ ∃ j, 3*m = 2*4^j+1 := by
  induction m using Nat.strong_induction_on with | h m ih => ?_
  unfold binomialOdd at *
  rcases (by omega : m%4=1 ∨ m%8=3 ∨ m%8=7) with h|h|h
  · obtain ⟨u,rfl⟩ : ∃ u, m = 4*u+1 := ⟨m/4, by omega⟩
    rw [show 4*(4*u+1)-1 = 2*(2*(4*u)+1)+1 by omega, show 4*u+1 = 2*(2*u+0)+1 by omega]
    simp (disch := omega) only [Q, le_refl, zero_le, true_and]
    constructor
    · intro h; by_contra c; rcases u with _|u
      · exact c ⟨0, rfl⟩
      · exact N _ (by omega) h
    · rintro ⟨_|j, h⟩ <;> simp only [pow_succ, pow_zero] at h
      · obtain rfl : u = 0 := by omega
        decide
      · omega
  · obtain ⟨v,rfl⟩ : ∃ v, m = 8*v+3 := ⟨m/8, by omega⟩
    have := ih (2*v+1) (by omega) (by omega)
    rw [show 4*(2*v+1)-1 = 2*(4*v+1)+1 by omega] at this
    rw [show 4*(8*v+3)-1 = 2*(2*(2*(4*v+1)+0)+1)+1 by omega, show 8*v+3 = 2*(2*(2*v+0)+1)+1 by omega]
    simp (disch := omega) only [Q, le_refl, true_and] at this ⊢
    rw [this]
    constructor
    · rintro ⟨j,h⟩; exact ⟨j+1, by rw [pow_succ]; omega⟩
    · rintro ⟨_|j,h⟩ <;> simp only [pow_succ, pow_zero] at h
      · omega
      · exact ⟨j, by omega⟩
  · obtain ⟨v,rfl⟩ : ∃ v, m = 8*v+7 := ⟨m/8, by omega⟩
    rw [show 4*(8*v+7)-1 = 2*(2*(2*(4*v+3)+0)+1)+1 by omega, show 8*v+7 = 2*(2*(2*v+1)+1)+1 by omega]
    simp (disch := omega) only [Q]
    refine iff_of_false (by omega) ?_
    rintro ⟨_|j,h⟩ <;> simp only [pow_succ, pow_zero] at h <;> omega

theorem E (x : ℕ) : 4^x = (2^x)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem F {n : ℕ} (hn : 0 < n) : (4^n : ℕ)%4 = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_pow_self _ hn.ne')

theorem S (a b : ℕ) : (1+4^a+4^b : ℕ)%4 ≠ 0 := by
  rcases a with _|a <;> rcases b with _|b <;> simp [pow_succ] <;> omega

theorem R {s k : ℕ} (hs : s%4 ≠ 0) (x h) (he : 4^x*s = 4^h*k^2) : ∃ t r, k = 2^t*r ∧ r^2 = s := by
  induction h generalizing x with
  | zero =>
    rw [pow_zero, one_mul, E] at he
    obtain ⟨r, rfl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).1 (⟨s, he.symm⟩ : (2^x)^2 ∣ k^2)
    exact ⟨x, r, rfl, by rw [mul_pow] at he; exact (Nat.eq_of_mul_eq_mul_left (by positivity) he).symm⟩
  | succ h ih => rcases x with _|x <;> simp [pow_succ', mul_assoc] at he <;> first | omega | exact ih x (by rwa [sq])

theorem sq_power {a b r : ℕ} (hab : a ≤ b)
    (he : r^2 = 1+4^a+4^b) : b+1 = 2*a ∧ r=2^b+1 := by
  have ha : 0 < a := by
    by_contra hh
    have haz : a=0 := by omega
    have hr : r^2%4=0 ∨ r^2%4=1 := by
      rw [pow_two, Nat.mul_mod]
      have ht : r%4 = 0 ∨ r%4 = 1 ∨ r%4 = 2 ∨ r%4 = 3 := by omega
      rcases ht with h | h | h | h <;> norm_num [h]
    by_cases hb : b=0
    · rw [he,haz,hb] at hr
      norm_num at hr
    · have hbm := F (n := b) (by omega)
      rw [he,haz,pow_zero] at hr
      omega
  have hbb : 0 < b := by omega
  have hf : (4^b : ℕ) = (2^b)^2 := by rw [← pow_mul, mul_comm b 2,pow_mul]; norm_num
  have hPa : (4^a : ℕ) = 2^(2*a) := by rw [pow_mul]; norm_num
  let P : ℕ := 2^b
  have hP : 0 < P := by positivity
  have hpf : (4^b : ℕ) = P^2 := hf
  rw [hpf] at he
  have hrlo : P < r := by
    by_contra h
    have h1 : r^2 ≤ P^2 := Nat.pow_le_pow_left (by omega) _
    exact (not_lt_of_ge h1) (by rw [he]; exact Nat.lt_add_of_pos_left (by positivity))
  have hlarge : b < 2*a := by
    by_contra! h
    have h1 : (4^a : ℕ) ≤ P := by
      rw [hPa]
      exact Nat.pow_le_pow_right (by decide) h
    have h2 : (P+1)^2 ≤ r^2 := Nat.pow_le_pow_left (by omega) _
    nlinarith only [he,h1,h2,hP]
  have hsmall : 2*a ≤ b+1 := by
    by_contra! hs
    have ha2 : 2 ≤ a := by omega
    have hp4 : 4 ≤ P := by
      simpa [P] using Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ b by omega)
    have heo : r%2=1 := by
      have hm : (r*r)%2=1 := by
        rw [← pow_two, he, ← hpf]
        have ha4 := F ha
        have hb4 := F hbb
        omega
      by_contra h0
      have hr0 : r%2=0 := by omega
      rw [Nat.mul_mod, hr0] at hm
      contradiction
    let u := (r-1)/2
    have hu : 0 < u := by dsimp [u]; omega
    have hru : r = 2*u+1 := by dsimp [u]; omega
    let A : ℕ := 4^(a-1)
    have hAs : IsPrimePow A := by
      unfold A
      rw [isPrimePow_nat_iff]
      refine ⟨2,2*(a-1),Nat.prime_two,by omega,?_⟩
      rw [pow_mul]
      norm_num
    have h4a : (4^a : ℕ) = 4*A := by
      dsimp [A]
      conv_lhs => rw [show a = (a-1)+1 by omega,pow_succ,mul_comm]
    have hbpow : (4^b : ℕ) = 4^a*4^(b-a) := by rw [← pow_add, show a+(b-a)=b by omega]
    have hAeq : u*(u+1) = A*(1+4^(b-a)) := by
      rw [hru, ← hpf, hbpow, h4a] at he
      nlinarith only [he]
    have hdiv : A ∣ u*(u+1) := ⟨_,hAeq⟩
    have hcop : Nat.Coprime u (u+1) := by simp
    have huA : u+1 < A := by
      have ha_le : (4^a : ℕ) ≤ 4^b := Nat.pow_le_pow_right (by decide) hab
      rw [hpf] at ha_le
      have hr2 : r ≤ 2*P := by
        by_contra h
        have hs2 : (2*P)^2 ≤ r^2 := Nat.pow_le_pow_left (by omega) _
        nlinarith only [hs2, he, ha_le, hp4, sq_nonneg ((P : ℤ)-4)]
      have hrhi : r+1 < 2*P := by
        by_contra h
        have hh : (2*P)^2 ≤ (r+1)^2 := Nat.pow_le_pow_left (by omega) _
        nlinarith only [hh, he, ha_le, hr2, hp4, sq_nonneg ((P : ℤ)-4)]
      have hcap : 2*P ≤ 2*A := by
        have hab' : b ≤ 2*(a-1) := by omega
        have h := Nat.pow_le_pow_right (by decide : 0 < 2) hab'
        rw [pow_mul] at h
        exact Nat.mul_le_mul_left _ (by simpa [P,A] using h)
      omega
    rcases (hcop.isPrimePow_dvd_mul hAs).mp hdiv with h | h
    · have hh := Nat.le_of_dvd hu h
      omega
    · have hh := Nat.le_of_dvd (Nat.succ_pos _) h
      omega
  have heq : b+1=2*a := by omega
  have hs : (4^a : ℕ) = 2*P := by
    rw [hPa, ← heq, pow_succ]
    dsimp [P]
    omega
  have hr : r = P+1 := by
    rw [hs] at he
    by_contra h
    have ht : P+2 ≤ r := by omega
    have hsq : (P+2)^2 ≤ r^2 := Nat.pow_le_pow_left ht _
    nlinarith only [he,hsq,hP]
  exact ⟨heq,hr⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a173195.main := by
  intro k hk
  constructor
  · rintro ⟨h,x,a,b,hab,he⟩
    obtain ⟨t,r,rfl,hs⟩ := R (S a b) x h he
    obtain ⟨hb,rfl⟩ := sq_power hab hs
    obtain ⟨j, rfl⟩ : ∃ j, b = 2*j+1 := ⟨a-1, by omega⟩
    rw [pow_succ', pow_mul] at *
    norm_num at *
    have : (2*4^j+1)%3 = 0 := by simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    refine ⟨2^t*((2*4^j+1)/3), Nat.mul_pos (by positivity) (by omega), (D _ _ (by omega)).2 ((O _ (by omega)).2 ⟨j, by omega⟩), ?_⟩
    rw [← mul_assoc, mul_comm 3, mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero this)]
  · rintro ⟨m,hm,hb,rfl⟩
    obtain ⟨t,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
    obtain ⟨j,hj⟩ := (O u (Nat.odd_iff.1 hu)).1 ((D t u hu.pos).1 hb)
    refine ⟨0,t,j+1,2*j+1,by omega,?_⟩
    rw [show 3*(2^t*u) = 2^t*(3*u) by ring, hj, E]
    ring
