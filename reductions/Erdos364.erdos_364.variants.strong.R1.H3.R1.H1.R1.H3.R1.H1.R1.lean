import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.Pell
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
A nonfundamental Pell solution with an even square first coordinate is a
pth power of another positive solution for some odd prime p. Its first
coordinate is T_p(a). If T_p(a) is a square, the squarefree part of a is
one or p. Congruences modulo eight restrict the index in both cases.
-/

open Pell Polynomial Polynomial.Chebyshev

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H1_R1

/-- Exclude square values at a positive even square for viable prime indices. -/
def H1 : Prop :=
  ∀ p b x : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 7) → 0 < b → b % 2 = 0 →
    (T ℤ (p : ℤ)).eval ((b : ℤ) ^ 2) ≠ (x : ℤ) ^ 2

/-- At a prime index one modulo four, exclude square values at a positive
even square times the index. -/
def H2 : Prop :=
  ∀ p b x : ℕ, p.Prime → p % 4 = 1 → 0 < b → b % 2 = 0 →
    (T ℤ (p : ℤ)).eval ((p : ℤ) * (b : ℤ) ^ 2) ≠ (x : ℤ) ^ 2

section Proof

private lemma eval_step (a : ℤ) (n : ℕ) :
    (T ℤ ((n+2 : ℕ) : ℤ)).eval a =
      2*a*(T ℤ ((n+1 : ℕ) : ℤ)).eval a - (T ℤ (n : ℤ)).eval a := by
  push_cast
  rw [T_add_two]
  simp

private lemma eval_parity (a : ℤ) (k : ℕ) :
    (T ℤ ((2*k : ℕ) : ℤ)).eval a % 2 = 1 ∧
      (T ℤ ((2*k+1 : ℕ) : ℤ)).eval a % 2 = a % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep (n : ℕ) :
        (T ℤ ((n+2 : ℕ) : ℤ)).eval a % 2 = (T ℤ (n : ℤ)).eval a % 2 := by
      rw [eval_step]
      have hmul : (2*a*(T ℤ ((n+1 : ℕ) : ℤ)).eval a) % 2 = 0 := by
        exact Int.emod_eq_zero_of_dvd ⟨a*(T ℤ ((n+1 : ℕ) : ℤ)).eval a, by ring⟩
      omega
    constructor
    · rw [show 2*(k+1) = 2*k+2 by omega, hstep]
      exact ih.1
    · rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, hstep]
      exact ih.2

private lemma eval_pair (a : ℤ) (k : ℕ) :
    (∃ u : ℤ, (T ℤ ((2*k : ℕ) : ℤ)).eval a = (-1)^k + a^2*u) ∧
    (∃ v : ℤ, (T ℤ ((2*k+1 : ℕ) : ℤ)).eval a =
      a*((-1)^k*(2*(k : ℤ)+1) + a^2*v)) := by
  induction k with
  | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | succ k ih =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ih
    let U := 2*((-1)^k*(2*(k : ℤ)+1) + a^2*v) - u
    have he : (T ℤ ((2*(k+1) : ℕ) : ℤ)).eval a = (-1)^(k+1) + a^2*U := by
      rw [show 2*(k+1) = 2*k+2 by omega, eval_step, hu, hv, pow_succ]
      dsimp [U]
      ring
    refine ⟨⟨U, he⟩, ⟨2*U-v, ?_⟩⟩
    have key : (T ℤ ((2*k+1+2 : ℕ) : ℤ)).eval a =
        2*a*(T ℤ ((2*(k+1) : ℕ) : ℤ)).eval a - (T ℤ ((2*k+1 : ℕ) : ℤ)).eval a := by
      rw [eval_step, show 2*k+1+1 = 2*(k+1) by omega]
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, key, he, hv, pow_succ, pow_succ]
    push_cast
    ring

private lemma pell_trace {d : ℤ} (a : Solution₁ d) (n : ℕ) :
    (a^n).x = (T ℤ (n : ℤ)).eval a.x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k hk hnext =>
    rw [eval_step, ← hk, ← hnext]
    have first : (a^(k+1)).x = (a^k).x*a.x + d*((a^k).y*a.y) := by
      rw [pow_succ, Solution₁.x_mul]
    have hstep : (a^(k+2)).x =
        (a^(k+1)).x*a.x + d*(((a^k).x*a.y + (a^k).y*a.x)*a.y) := by
      rw [pow_succ, Solution₁.x_mul, pow_succ a k, Solution₁.x_mul, Solution₁.y_mul]
    rw [hstep, first]
    linear_combination -(a^k).x * a.prop

private lemma kernel_eq_of_square_mul {a b x : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a*b = x^2) :
    ∃ s u v : ℕ, 0 < u ∧ a = s*u^2 ∧ b = s*v^2 := by
  obtain ⟨s,u,hs,hu,ha',hsf⟩ := Nat.sq_mul_squarefree_of_pos ha
  obtain ⟨t,v,ht,hv,hb',htf⟩ := Nat.sq_mul_squarefree_of_pos hb
  have hsEq : s.factorization = t.factorization := by
    ext q
    have leS := (Nat.squarefree_iff_factorization_le_one hs.ne').mp hsf q
    have leT := (Nat.squarefree_iff_factorization_le_one ht.ne').mp htf q
    have heq := congrArg (fun m : ℕ => m.factorization q) h
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, ← ha', ← hb',
      Nat.factorization_mul (pow_ne_zero _ hu.ne') hs.ne',
      Nat.factorization_mul (pow_ne_zero _ hv.ne') ht.ne'] at heq
    simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at heq
    omega
  have hst := Nat.dvd_antisymm
    ((Nat.factorization_le_iff_dvd hs.ne' ht.ne').mp hsEq.le)
    ((Nat.factorization_le_iff_dvd ht.ne' hs.ne').mp hsEq.ge)
  subst t
  exact ⟨s,u,v,hu,by rw [← ha', mul_comm],by rw [← hb', mul_comm]⟩

private lemma kernel_eq_one_or_prime {p s u v : ℕ} (hp : p.Prime)
    (k : ℕ) (c : ℤ)
    (h : (s : ℤ)*(v : ℤ)^2 = (-1)^k*(p : ℤ) + ((s : ℤ)*(u : ℤ)^2)^2*c) :
    s = 1 ∨ s = p := by
  have hi : (s : ℤ) ∣ (-1 : ℤ)^k*(p : ℤ) := by
    refine ⟨(v : ℤ)^2 - (s : ℤ)*(u : ℤ)^4*c, ?_⟩
    linear_combination -h
  have hsInt : (s : ℤ) ∣ (p : ℤ) := by
    have hmul := dvd_mul_of_dvd_right hi ((-1 : ℤ)^k)
    rw [← mul_assoc, ← mul_pow] at hmul
    simpa using hmul
  have hsn : s ∣ p := by exact_mod_cast hsInt
  exact (Nat.dvd_prime hp).mp hsn

private lemma int_square_mod8 (a : ℤ) : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have h₀ := Int.emod_nonneg a (by decide : (8 : ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 8)
  interval_cases a % 8 <;> norm_num

/-- An even positive base with a square value at an odd prime index is
an even square or the index times an even square. The index is one or
seven modulo eight in the first case, and one modulo four in the second. -/
theorem prime_trace_square {a p x : ℕ} (ha : 0 < a) (hae : a % 2 = 0)
    (hp : p.Prime) (hp2 : p ≠ 2) (hx : 0 < x)
    (h : (T ℤ (p : ℤ)).eval (a : ℤ) = (x : ℤ)^2) :
    (∃ u : ℕ, 0 < u ∧ u % 2 = 0 ∧ a = u^2 ∧ (p % 8 = 1 ∨ p % 8 = 7)) ∨
    (∃ u : ℕ, 0 < u ∧ u % 2 = 0 ∧ a = p*u^2 ∧ p % 4 = 1) := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let k := p/2
  have hk : p = 2*k+1 := by dsimp [k]; omega
  obtain ⟨c,hc⟩ := (eval_pair (a : ℤ) k).2
  rw [← hk] at hc
  have hpcast : (p : ℤ) = 2*(k : ℤ)+1 := by exact_mod_cast hk
  rw [← hpcast, h] at hc
  let B := (-1 : ℤ)^k*(p : ℤ)+(a : ℤ)^2*c
  have hB : 0 < B := by
    have hx' : (0 : ℤ) < x := by exact_mod_cast hx
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    change (x : ℤ)^2 = (a : ℤ)*B at hc
    have ht : (0 : ℤ) < (a : ℤ)*B := hc ▸ sq_pos_of_pos hx'
    exact pos_of_mul_pos_right ht ha'.le
  let b := B.toNat
  have hbcast : (b : ℤ) = B := Int.toNat_of_nonneg hB.le
  have hb : 0 < b := by exact_mod_cast (hbcast.symm ▸ hB)
  have hprod : a*b = x^2 := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [hbcast]
    exact hc.symm
  obtain ⟨s,u,v,hu,has,hbs⟩ := kernel_eq_of_square_mul ha hb hprod
  have hkernel : (s : ℤ)*(v : ℤ)^2 = (-1 : ℤ)^k*(p : ℤ) + ((s : ℤ)*(u : ℤ)^2)^2*c := by
    have hA : (a : ℤ) = (s : ℤ)*(u : ℤ)^2 := by exact_mod_cast has
    have hBs : (b : ℤ) = (s : ℤ)*(v : ℤ)^2 := by exact_mod_cast hbs
    rw [← hA, ← hBs, hbcast]
  have hsplit := kernel_eq_one_or_prime hp k c hkernel
  have he : u % 2 = 0 := by
    have hso : s % 2 = 1 := hsplit.elim (fun e => by simp [e]) (fun e => by simpa [e] using hodd)
    rw [has, Nat.mul_mod, Nat.pow_mod, hso] at hae
    by_contra hu'
    have hu1 : u % 2 = 1 := by omega
    simp [hu1] at hae
  have h8 : (8 : ℤ) ∣ (u : ℤ)^4*c := by
    have hd : (2 : ℤ) ∣ (u : ℤ) := by exact_mod_cast Nat.dvd_iff_mod_eq_zero.mpr he
    obtain ⟨t,ht⟩ := hd
    refine ⟨2*t^4*c, ?_⟩
    rw [ht]
    ring
  have hpz : (p : ℤ)%2 = 1 := by exact_mod_cast hodd
  rcases hsplit with hs1 | hsp
  · refine Or.inl ⟨u,hu,he,by simpa [hs1] using has,?_⟩
    have eq : (v : ℤ)^2 = (-1 : ℤ)^k*(p : ℤ)+(u : ℤ)^4*c := by
      simpa [hs1, ← pow_mul] using hkernel
    have hmod : (v : ℤ)^2 % 8 = ((-1 : ℤ)^k*(p : ℤ)) % 8 := by
      rw [eq, Int.add_emod, Int.emod_eq_zero_of_dvd h8, add_zero, Int.emod_emod]
    have hres := int_square_mod8 (v : ℤ)
    rcases Nat.even_or_odd k with hke | hko
    · left
      rw [hke.neg_one_pow, one_mul] at hmod
      exact_mod_cast (show (p : ℤ) % 8 = 1 by omega)
    · right
      rw [hko.neg_one_pow, neg_one_mul] at hmod
      exact_mod_cast (show (p : ℤ) % 8 = 7 by omega)
  · subst s
    refine Or.inr ⟨u,hu,he,has,?_⟩
    by_contra hp4
    have hkodd : k % 2 = 1 := by omega
    have hsign : (-1 : ℤ)^k = -1 :=
      (Nat.odd_iff.mpr hkodd).neg_one_pow
    have hcancel : (v : ℤ)^2 = -1 + (p : ℤ)*(u : ℤ)^4*c := by
      apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
      rw [hsign] at hkernel
      linear_combination hkernel
    have hd8 : (8 : ℤ) ∣ (p : ℤ)*(u : ℤ)^4*c := by
      rw [mul_assoc]
      exact h8.mul_left _
    have hmod : (v : ℤ)^2 % 8 = 7 := by
      rw [hcancel, Int.add_emod, Int.emod_eq_zero_of_dvd hd8]
      norm_num
    have hres := int_square_mod8 (v : ℤ)
    omega

theorem main : H1 → H2 →
    OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro hS hP x d z hx he hd _ hz h r s hs hPell
  have hD : (0 : ℤ) < d := by exact_mod_cast (show 0 < d by omega)
  have hZ : (0 : ℤ) < z := by exact_mod_cast hz
  have hX : (0 : ℤ) < x := by exact_mod_cast hx
  have hquart : (x : ℤ)^4 = (d : ℤ)*(z : ℤ)^2+1 := by exact_mod_cast h
  let A : Solution₁ (d : ℤ) := Solution₁.mk ((x : ℤ)^2) z (by
    linear_combination hquart)
  have ha₁ : 1 < A.x := by
    change (1 : ℤ) < (x : ℤ)^2
    have hpos : 0 < (d : ℤ)*(z : ℤ)^2 := mul_pos hD (sq_pos_of_pos hZ)
    have hne : (x : ℤ) ≠ 1 := by
      intro e
      rw [e] at hquart
      norm_num at hquart
      omega
    have htwo : 2 ≤ (x : ℤ) := by omega
    nlinarith
  obtain ⟨U,hU⟩ := IsFundamental.exists_of_not_isSquare hD (Solution₁.d_nonsquare_of_one_lt_x ha₁)
  obtain ⟨m,hm⟩ := hU.eq_pow_of_nonneg (show 0 < A.x by omega) (show 0 ≤ (z : ℤ) from hZ.le)
  have haMod : A.x % 2 = 0 := by
    change ((x : ℤ)^2) % 2 = 0
    have hdvd : (2 : ℤ) ∣ (x : ℤ) := by
      exact_mod_cast Nat.dvd_iff_mod_eq_zero.mpr he
    exact Int.emod_eq_zero_of_dvd (dvd_pow hdvd (by decide))
  have hmOdd : m % 2 = 1 := by
    by_contra hm'
    have eq : m = 2*(m/2) := by omega
    apply (show (0:ℤ) ≠ 1 by decide)
    calc
      0 = A.x % 2 := haMod.symm
      _ = 1 := by rw [hm, pell_trace, eq]; exact (eval_parity _ _).1
  have hmOne : m = 1 := by
    by_contra hn
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨k,hk⟩ := hpd
    have hp2 : p ≠ 2 := by intro e; subst p; omega
    let B := U^k
    have hB : 0 < B.x := Solution₁.x_pow_pos hU.x_pos k
    let a := B.x.toNat
    have ha : (a : ℤ) = B.x := Int.toNat_of_nonneg hB.le
    have hapos : 0 < a := by exact_mod_cast (ha.symm ▸ hB)
    have heq : A = B^p := by
      rw [hm,hk,mul_comm,pow_mul]
    have htrace := pell_trace B p
    have hae : a % 2 = 0 := by
      have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      have heq' : p = 2*(p/2)+1 := by omega
      have heven := (eval_parity B.x (p/2)).2
      rw [← heq', ← htrace, ← heq, haMod, ← ha] at heven
      exact_mod_cast heven.symm
    have hsq : (T ℤ (p : ℤ)).eval (a : ℤ) = (x : ℤ)^2 := by
      rw [ha, ← htrace, ← heq]
      rfl
    rcases prime_trace_square hapos hae hp hp2 hx hsq with
      ⟨u,hu,he,eq,h8⟩ | ⟨u,hu,he,eq,h4⟩
    · have e : (a : ℤ) = (u : ℤ)^2 := by exact_mod_cast eq
      exact hS p u x hp h8 hu he (e ▸ hsq)
    · have e : (a : ℤ) = (p : ℤ)*(u : ℤ)^2 := by exact_mod_cast eq
      exact hP p u x hp h4 hu he (e ▸ hsq)
  have hA : A = U := by simpa [hmOne] using hm
  have hr : 1 < (r : ℤ) := by
    have hs' : (0 : ℤ) < s := by exact_mod_cast hs
    have eq : (r : ℤ)^2 = (d : ℤ)*(s : ℤ)^2+1 := by exact_mod_cast hPell
    have ht : (0 : ℤ) < (d : ℤ)*(s : ℤ)^2 := mul_pos hD (sq_pos_of_pos hs')
    by_contra! hn
    have h0 : (0 : ℤ) ≤ r := by positivity
    interval_cases (r : ℤ) <;> norm_num at eq <;> omega
  let V : Solution₁ (d : ℤ) := Solution₁.mk r s (by exact_mod_cast
    (show (r : ℤ)^2 - (d : ℤ)*(s : ℤ)^2 = 1 by
      have eq : (r : ℤ)^2 = (d : ℤ)*(s : ℤ)^2+1 := by exact_mod_cast hPell
      omega))
  have hmin := hU.2.2 (show 1 < V.x from hr)
  rw [← hA] at hmin
  change (x : ℤ)^2 ≤ (r : ℤ) at hmin
  exact_mod_cast hmin

end Proof

end OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H1_R1
