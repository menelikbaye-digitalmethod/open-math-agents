import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1

/-!
# The prime-power component supplying 223

The unique factor of 223 comes from an odd exponent prime power. When 223
divides the base plus one, descent on the odd factors of that successor gives
two possible bases below 936599. The second base excludes both 607 and 991.
Otherwise the base is repeated and its square has order 3, 37 or 111 modulo
223. This order divides the exponent, while 223 itself cannot divide it.
-/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2



private theorem allow {q : ℕ} (hq : q ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ)) (h3 : q ≠ 3) (h5 : q ≠ 5) (h7 : q ≠ 7) :
    q ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ) := by
  simpa [h3, h5, h7] using hq


-- The table is closed under multiplication by every available prime, up to 2100.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem smooth_of_factors {t : ℕ} (hpos : 0 < t) (hle : t ≤ 2100)
    (hf : ∀ q, q.Prime → q ∣ t → q ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ)) : t ∈ ([1, 2, 4, 8, 16, 19, 31, 32, 38, 62, 64, 76, 124, 128, 152, 223, 248, 256, 304, 361, 446, 496, 512, 589, 607, 608, 722, 892, 961, 991, 992, 1024, 1178, 1213, 1214, 1216, 1444, 1783, 1784, 1922, 1982, 1984, 2048] : List ℕ) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h1 : t = 1
    · subst t; decide
    let q := t.minFac
    have qp : q.Prime := Nat.minFac_prime h1
    obtain ⟨b,hb⟩ := Nat.minFac_dvd t
    change t = q*b at hb
    have bp : 0 < b := by by_contra! h; simp [show b = 0 by omega] at hb; omega
    have bl : b < t := hb ▸ (by simpa using Nat.mul_lt_mul_of_pos_right qp.one_lt bp)
    have bd : b ∣ t := hb ▸ dvd_mul_left b q
    have qm := hf q qp (hb ▸ dvd_mul_right q b)
    have bm := ih b bl bp (bl.le.trans hle) (fun r rp rd => hf r rp (rd.trans bd))
    have table : ∀ r ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ), ∀ u ∈ ([1, 2, 4, 8, 16, 19, 31, 32, 38, 62, 64, 76, 124, 128, 152, 223, 248, 256, 304, 361, 446, 496, 512, 589, 607, 608, 722, 892, 961, 991, 992, 1024, 1178, 1213, 1214, 1216, 1444, 1783, 1784, 1922, 1982, 1984, 2048] : List ℕ), r*u ≤ 2100 → r*u ∈ ([1, 2, 4, 8, 16, 19, 31, 32, 38, 62, 64, 76, 124, 128, 152, 223, 248, 256, 304, 361, 446, 496, 512, 589, 607, 608, 722, 892, 961, 991, 992, 1024, 1178, 1213, 1214, 1216, 1444, 1783, 1784, 1922, 1982, 1984, 2048] : List ℕ) := by decide
    exact hb ▸ table q qm b bm (hb ▸ hle)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem small_table {p : ℕ} (hl : 152 ≤ p) (hh : p < 2100)
    (hf : ∀ q, q.Prime → q ∣ p+1 → q ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ)) (hp : p.Prime) : p ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ) := by
  have tbl : ∀ t ∈ ([1, 2, 4, 8, 16, 19, 31, 32, 38, 62, 64, 76, 124, 128, 152, 223, 248, 256, 304, 361, 446, 496, 512, 589, 607, 608, 722, 892, 961, 991, 992, 1024, 1178, 1213, 1214, 1216, 1444, 1783, 1784, 1922, 1982, 1984, 2048] : List ℕ), 152 ≤ t-1 → (t-1).Prime → t-1 ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ) := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have h := tbl (p+1) (smooth_of_factors (by omega) (by omega) hf)
  simpa using h (by simpa using hl) (by simpa using hp)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem linear_table {k : ℕ} (hp : 0 < k) (hl : k < 2100)
    (hf : ∀ q, q.Prime → q ∣ k → q ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ)) (hpp : (446*k-1).Prime) :
    k = 4 ∨ k = 589 ∨ k = 1783 := by
  have tbl : ∀ t ∈ ([1, 2, 4, 8, 16, 19, 31, 32, 38, 62, 64, 76, 124, 128, 152, 223, 248, 256, 304, 361, 446, 496, 512, 589, 607, 608, 722, 892, 961, 991, 992, 1024, 1178, 1213, 1214, 1216, 1444, 1783, 1784, 1922, 1982, 1984, 2048] : List ℕ), (446*t-1).Prime → t = 4 ∨ t = 589 ∨ t = 1783 := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  exact tbl k (smooth_of_factors hp hl.le hf) hpp
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem successor {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors) :
    p^n.factorization p+1 ∣ 2*n := by
  rw [← prod_eq_two_mul h, Nat.add_comm (p^n.factorization p) 1]
  exact Finset.dvd_prod_of_mem _ hp

private theorem small_factors {n : ℕ}
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (step : ∀ p, p.Prime → p ∣ n → 152 ≤ p → p < 2100 → p ≠ 223 →
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∣ n ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7) :
    ∀ p, p.Prime → p ∣ n → p < 2100 → p ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hpn hlt
    by_cases low : p < 152
    · rcases hs p hp hpn low with h|h|h|h|h|h <;> subst p <;> decide
    by_cases fix : p = 223
    · subst p; decide
    apply small_table (Nat.le_of_not_gt low) hlt _ hp
    intro q hq hd
    by_cases two : q = 2
    · subst q; decide
    obtain ⟨qn,q3,q5,q7⟩ := step p hp hpn (by omega) hlt fix q hq two hd
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have qo := Nat.odd_iff.mp (hq.odd_of_ne_two two)
    have qle := Nat.le_of_dvd (Nat.succ_pos p) hd
    have qne : q ≠ p := by
      rintro rfl
      have h1 := (Nat.dvd_add_right (dvd_refl q)).mp hd
      exact (Nat.not_le_of_gt hq.one_lt) (Nat.le_of_dvd (by decide : 0 < 1) h1)
    have l : q < p := by omega
    exact allow (ih q l hq qn (l.trans hlt)) q3 q5 q7

private theorem linear_base {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 223 ∣ p+1)
    (hf : ∀ q, q.Prime → q ∣ p+1 → q < 2100 → q ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ)) :
    p = 1783 ∨ p = 262693 ∨ p = 795217 ∨ 936599 ≤ p := by
  by_cases hi : 936599 ≤ p
  · exact Or.inr (Or.inr (Or.inr hi))
  have po := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hk : 446 ∣ p+1 := by omega
  obtain ⟨k,hk⟩ := hk
  have kp : p = 446*k-1 := by omega
  have kl : k < 2100 := by omega
  have hp' : (446*k-1).Prime := kp ▸ hp
  have ht := linear_table (k := k) (by omega) kl (by
    intro q hq hdq
    apply hf _ hq (hdq.trans (hk ▸ dvd_mul_left _ _))
    exact (Nat.le_of_dvd (by omega : 0 < k) hdq).trans_lt kl) hp'
  change k = 4 ∨ k = 589 ∨ k = 1783 at ht
  rcases ht with h|h|h <;> omega

private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem donor_order {p e : ℕ} (hd : 223 ∣ p^e+1) (hsq : ¬ 223^2 ∣ p^e+1) :
    Odd e ∧ ¬ 223 ∣ e ∧
    (¬ 223 ∣ p+1 → (orderOf ((p : ZMod 223)^2) ∈ ({3,37,111} : Finset ℕ)) ∧
      orderOf ((p : ZMod 223)^2) ∣ e) := by
  let : Fact (Nat.Prime 223) := ⟨by decide⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : (p : ZMod 223)^e = -1 := eq_neg_of_add_eq_zero_left hz
  have he : Odd e := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨u, hu⟩
    have hsq' : ((p : ZMod 223)^u)^2 = -1 := by
      simpa only [← pow_mul, Nat.mul_two, ← hu] using hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq' (by decide)
  have he223 : ¬ 223 ∣ e := by
    rintro ⟨u, rfl⟩
    let y := p^u
    have hy : 223 ∣ y+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      dsimp [y]
      push_cast
      rw [Nat.mul_comm 223 u, pow_mul, ZMod.pow_card] at hz
      exact hz
    have hy0 : ¬ 223 ∣ y := by omega
    have hp223 : Odd (223 : ℕ) := by decide
    have ht := padicValNat.pow_add_pow hp223 hy hy0 hp223
    rw [one_pow, padicValNat.self (by decide : 1 < 223)] at ht
    have pos := (dvd_iff_padicValNat_ne_zero (p := 223) (Nat.succ_ne_zero y)).mp hy
    have ht2 : 2 ≤ padicValNat 223 (y^223+1) := by
      rw [ht]
      exact Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr pos)
    have hpow : 223^2 ∣ y^223+1 := (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr ht2
    apply hsq
    simpa only [y, ← pow_mul, Nat.mul_comm u 223] using hpow
  refine ⟨he,he223,?_⟩
  intro hlin
  have hp0 : (p : ZMod 223) ≠ 0 := by
    intro h
    rw [h, zero_pow he.pos.ne'] at hn
    norm_num at hn
  have pe : ((p : ZMod 223)^2)^e = 1 := by
    rw [← pow_mul, Nat.mul_comm 2 e, pow_mul, hn]; norm_num
  have pf : ((p : ZMod 223)^2)^111 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hp0
  have dl := orderOf_dvd_of_pow_eq_one pf
  have dm := Nat.mem_divisors.mpr ⟨dl, by decide⟩
  rw [show (111 : ℕ).divisors = {1,3,37,111} by decide] at dm
  refine ⟨?_,orderOf_dvd_of_pow_eq_one pe⟩
  rcases Finset.mem_insert.mp dm with h | h
  · have hsq' := orderOf_eq_one_iff.mp h
    rcases sq_eq_one_iff.mp hsq' with hpos | hneg
    · rw [hpos, one_pow] at hn
      exact False.elim ((by decide : (1 : ZMod 223) ≠ -1) hn)
    · exfalso
      apply hlin
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hneg]; ring
  · exact h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (lo : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (simple : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 2100 → ¬ q^2 ∣ n)
    (h16 : 16 ∣ padicValNat 2 n) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) :
    (1783 ∈ n.primeFactors ∧ 223 ∣ 1783^n.factorization 1783+1 ∧
      Odd (n.factorization 1783) ∧ ¬ 223 ∣ n.factorization 1783) ∨ ((262693 ∈ n.primeFactors ∧ 223 ∣ 262693^n.factorization 262693+1 ∧
      Odd (n.factorization 262693) ∧ ¬ 223 ∣ n.factorization 262693) ∧ ¬ 607 ∣ n ∧ ¬ 991 ∣ n) ∨
    (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p^n.factorization p+1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 223 ∣ p+1 ∧ 936599 ≤ p) ∨
    (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p^n.factorization p+1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 2100 ≤ p ∧ p % 3 = 1 ∧ ¬ 223 ∣ p+1 ∧
        orderOf ((p : ZMod 223)^2) ∈ ({3,37,111} : Finset ℕ) ∧
        orderOf ((p : ZMod 223)^2) ∣ n.factorization p) := by
  have nz := hn.2.ne'
  have one {q : ℕ} (hq : q.Prime) (q2 : q ≠ 2) (ql : q < 2100) (qd : q ∣ n) :
      n.factorization q = 1 := by
    have hs := simple q hq q2 ql
    rw [hq.pow_dvd_iff_le_factorization nz] at hs
    have hp := hq.factorization_pos_of_dvd nz qd
    omega
  have clash {a b c : ℕ} (am : a ∈ n.primeFactors) (bp : b.Prime) (b2 : b ≠ 2)
      (bl : b < 2100) (bd : b ∣ n) (ab : a ≠ b)
      (cp : c.Prime) (c2 : c ≠ 2) (cl : c < 2100) (cb : c ∣ b+1) :
      ¬ c ∣ a^n.factorization a+1 :=
    collision hn am (Nat.mem_primeFactors.mpr ⟨bp,bd,nz⟩) ab (one bp b2 bl bd)
      cp c2 (simple c cp c2 cl) cb
  have sieve {a : ℕ} (am : a ∈ n.primeFactors) (a5 : a ≠ 5) (a19 : a ≠ 19) (a223 : a ≠ 223)
      {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (qd : q ∣ a^n.factorization a+1) :
      q ∣ n ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 := by
    refine ⟨((Nat.coprime_primes qp Nat.prime_two).mpr q2).dvd_of_dvd_mul_left
      (qd.trans (successor hn am)), ?_, ?_, ?_⟩
    · rintro rfl
      exact clash am (by decide) (by decide) (by decide) h5 a5 qp q2 (by decide) (by decide) qd
    · rintro rfl
      exact clash am (by decide) (by decide) (by decide) h19 a19 qp q2 (by decide) (by decide) qd
    · rintro rfl
      exact clash am (by decide) (by decide) (by decide) h223 a223 qp q2 (by decide) (by decide) qd
  have allsmall := small_factors lo (by
    intro p hp hpn pl ph p223 q hq q2 hd
    apply sieve (Nat.mem_primeFactors.mpr ⟨hp,hpn,nz⟩) (by omega) (by omega) p223 hq q2
    simpa [one hp (by omega) ph hpn] using hd)
  have hprod : 223 ∣ ∏ q ∈ n.primeFactors, (1+q^n.factorization q) := by
    rw [prod_eq_two_mul hn]; exact h223.mul_left _
  obtain ⟨p,pm,hd⟩ := (Nat.Prime.prime (show Nat.Prime 223 by decide)).dvd_finsetProd_iff _ |>.mp hprod
  rw [Nat.add_comm] at hd
  have pp := Nat.prime_of_mem_primeFactors pm
  have pn := Nat.dvd_of_mem_primeFactors pm
  have hsq : ¬ 223^2 ∣ p^n.factorization p+1 := fun h =>
    simple 223 (by decide) (by decide) (by decide)
      ((show (223^2).Coprime 2 by decide).dvd_of_dvd_mul_left (h.trans (successor hn pm)))
  obtain ⟨odd,ne223,nonlin⟩ := donor_order hd hsq
  have D : (p ∈ n.primeFactors ∧ 223 ∣ p^n.factorization p+1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) := ⟨pm,hd,odd,ne223⟩
  have p2 : p ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two] at odd
    obtain ⟨u,hu⟩ := odd
    omega
  have small_ne {b : ℕ} (bp : b.Prime) (b2 : b ≠ 2) (bl : b < 2100) (hb : ¬ 223 ∣ b+1) :
      p ≠ b := by
    rintro rfl
    exact hb (by simpa [one bp b2 bl pn] using hd)
  have s := fun {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) =>
    sieve pm (small_ne (by decide : Nat.Prime 5) (by decide) (by decide) (by decide))
      (small_ne (by decide : Nat.Prime 19) (by decide) (by decide) (by decide))
      (small_ne (by decide : Nat.Prime 223) (by decide) (by decide) (by decide)) qp q2
  have suc : p+1 ∣ p^n.factorization p+1 := by simpa using odd.nat_add_dvd_pow_add_pow p 1
  by_cases lin : 223 ∣ p+1
  · have tbl := linear_base pp p2 lin (by
      intro q qp qd ql
      by_cases q2 : q = 2
      · subst q; decide
      obtain ⟨qn,q3,q5,q7⟩ := s qp q2 (qd.trans suc)
      exact allow (allsmall q qp qn ql) q3 q5 q7)
    rcases tbl with h|h|h|h
    · exact Or.inl (h ▸ D)
    · subst p
      refine Or.inr (Or.inl ⟨D,?_,?_⟩)
      · intro hx
        exact clash pm (by decide) (by decide) (by decide) hx (by decide : 262693 ≠ 607)
          (by decide : Nat.Prime 19) (by decide) (by decide) (by decide) ((by decide : 19 ∣ 262693+1).trans suc)
      · intro hx
        exact clash pm (by decide) (by decide) (by decide) hx (by decide : 262693 ≠ 991)
          (by decide : Nat.Prime 31) (by decide) (by decide) (by decide) ((by decide : 31 ∣ 262693+1).trans suc)
    · subst p
      have h1783 := (s (by norm_num : Nat.Prime 1783) (by decide) ((by decide : 1783 ∣ 795217+1).trans suc)).1
      exact False.elim (clash pm (by norm_num : Nat.Prime 1783) (by decide) (by decide) h1783 (by decide : 795217 ≠ 1783)
        (by decide : Nat.Prime 223) (by decide) (by decide) (by decide) hd)
    · exact Or.inr (Or.inr (Or.inl ⟨p,D,lin,h⟩))
  · have big : 2100 ≤ p := by
      by_contra! h
      exact lin (by simpa [one pp p2 h pn] using hd)
    have n3 : ¬ 3 ∣ p+1 := fun h => (s (by decide : Nat.Prime 3) (by decide) (h.trans suc)).2.1 rfl
    have p3 : ¬ 3 ∣ p := fun h => (ne_of_lt (by omega : 3 < p)) ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp h)
    exact Or.inr (Or.inr (Or.inr ⟨p,D,big,by omega,lin,nonlin lin⟩))

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ((1783 ∈ n.primeFactors ∧ 223 ∣ 1783^n.factorization 1783+1 ∧
      Odd (n.factorization 1783) ∧ ¬ 223 ∣ n.factorization 1783)) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ((262693 ∈ n.primeFactors ∧ 223 ∣ 262693^n.factorization 262693+1 ∧
      Odd (n.factorization 262693) ∧ ¬ 223 ∣ n.factorization 262693) ∧ ¬ 607 ∣ n ∧ ¬ 991 ∣ n) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p^n.factorization p+1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 223 ∣ p+1 ∧ 936599 ≤ p) → padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p^n.factorization p+1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 2100 ≤ p ∧ p % 3 = 1 ∧ ¬ 223 ∣ p+1 ∧
      orderOf ((p : ZMod 223)^2) ∈ ({3,37,111} : Finset ℕ) ∧ orderOf ((p : ZMod 223)^2) ∣ n.factorization p) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223
  have big := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 (fun z hz => ⟨((hS z).mp hz).1,ha z hz⟩) hb
  have sim : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 2100 → ¬ q^2 ∣ n :=
    fun q qp q2 ql qs => (Nat.not_le_of_gt ql) (big q ((hS q).mpr ⟨qp,q2,qs⟩))
  rcases classify hn hlo sim h16 h5 h19 h223 with h|h|h|h
  · have := hA n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h
    omega
  · have := hB n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h
    omega
  · have := hC n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h
    omega
  · have := hD n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2
