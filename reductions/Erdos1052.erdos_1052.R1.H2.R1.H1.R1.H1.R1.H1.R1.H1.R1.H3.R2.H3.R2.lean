import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2.H3
-- Credit: @cole-dexter

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H3_R2

-- The order calculation adapts the argument of @joshuadc11 in the exponent-seven branch.
private lemma prime_pow_add_one_dvd_pow2 {a q : ℕ} (ha : 0 < a) (h20 : 1048576 ∣ a)
    (hq : q.Prime) (hdvd : q ∣ 2 ^ a + 1) : 2097152 ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hmod : (2 ^ a + 1) % 2 = 1 := by
      have : 2 ^ a % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 ha.ne')
      omega
    omega
  obtain ⟨u,hu⟩ := h20
  let s : ℕ := 20
  have hu' : a = 2 ^ s * u := by simpa [s] using hu
  have : Fact q.Prime := ⟨hq⟩
  have h2q : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
    exact hq2 this
  let x : (ZMod q)ˣ := Units.mk0 ((2 : ZMod q) ^ u) (pow_ne_zero u h2q)
  have hpow_neg1 : x ^ (2 ^ s) = -1 := by
    ext
    simp only [x, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one]
    rw [← pow_mul, mul_comm u (2 ^ s), ← hu']
    have hcast : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at hcast
    exact eq_neg_of_add_eq_zero_left hcast
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hneg1 : (-1 : (ZMod q)ˣ) ≠ 1 := by
    intro h
    have hval : (-1 : ZMod q) = 1 := congrArg Units.val h
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by linear_combination -hval
      simpa [one_add_one_eq_two] using this
    exact h2q h2z
  have hpow_ne1 : x ^ (2 ^ s) ≠ 1 := by rw [hpow_neg1]; exact hneg1
  have hpow_eq1 : x ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ, pow_mul, hpow_neg1]
    norm_num
  have hord : orderOf x = 2 ^ (s + 1) := orderOf_eq_prime_pow hpow_ne1 hpow_eq1
  have hdvd_card : orderOf x ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
  rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdvd_card
  exact hdvd_card

-- Following a supplier strictly increases the prime. The factor 244 can only
-- supply 61, whose only ordinary child is 31. Neither exceptional vertex
-- can supply any other ordinary prime. Consequently both the supplier of
-- 5 and the vertex 7 must lead to factors of the binary seed.
private theorem reach_seed {P : Finset ℕ} {n m : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hn : 0 < n) (hd : ∀ p ∈ P, p ∣ n)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (c : ℕ) (hc : c ∈ P) (h31 : c ≠ 31) (h61 : c ≠ 61) :
    ∃ r : ℕ, r.Prime ∧ r ∣ 2^m+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ∣ n ∧ x < y ∧ x ∣ y+1) c r := by
  have pr := (hp c hc).1
  by_cases root : c ∣ 2^m+1
  · exact ⟨c, pr, root, .refl⟩
  have d := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hc).mul_left (2^(m+1)*3^5)
  rw [← E] at d
  rcases pr.dvd_mul.mp d with d | d
  · rcases pr.dvd_mul.mp d with d | d
    · exact (root d).elim
    · change c ∣ 244 at d
      rw [show 244 = 2^2*61 by decide] at d
      rcases pr.dvd_mul.mp d with d | d
      · exact ((hp c hc).2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
          (pr.dvd_of_dvd_pow d))).elim
      · exact (h61 ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp d)).elim
  · obtain ⟨p,hpP,div⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp d
    have hcp : c < p := by
      have h1 := Nat.le_of_dvd (Nat.succ_pos p) div
      have cp := pr.eq_two_or_odd.resolve_left (hp c hc).2
      have pp := (hp p hpP).1.eq_two_or_odd.resolve_left (hp p hpP).2
      by_contra! hsmall
      have he : c = p := by omega
      subst p
      have one : c ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl c)).mpr div
      have := Nat.le_of_dvd (by decide : 0 < 1) one
      have := pr.two_le
      omega
    have p31 : p ≠ 31 := by
      rintro rfl
      change c ∣ 2^5 at div
      exact (hp c hc).2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
        (pr.dvd_of_dvd_pow div))
    have p61 : p ≠ 61 := by
      rintro rfl
      change c ∣ 2*31 at div
      rcases pr.dvd_mul.mp div with e | e
      · exact (hp c hc).2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp e)
      · exact h31 ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp e)
    obtain ⟨r,hr,dr,path⟩ := reach_seed hp hn hd E p hpP p31 p61
    exact ⟨r,hr,dr,path.head ⟨(hp p hpP).1,hd p hpP,hcp,div⟩⟩
termination_by n - c
decreasing_by
  have upper := Nat.le_of_dvd hn (hd p hpP)
  omega

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 1048576 ∣ padicValNat 2 n → 5 ∣ n →
    7 ∣ n → ¬19 ∣ n → (∃ q r : ℕ, q.Prime ∧ q ∣ n ∧ 19 < q ∧ 5 ∣ q + 1 ∧
      r.Prime ∧ 2097152 ∣ r - 1 ∧ r ∣ 2 ^ padicValNat 2 n + 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ∣ n ∧ x < y ∧ x ∣ y + 1) q r ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ∣ n ∧ x < y ∧ x ∣ y + 1) 7 r) → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 1048576 ∣ padicValNat 2 n → 5 ∣ n →
    7 ∣ n → ¬19 ∣ n → (∃ q r s : ℕ, q.Prime ∧ q ∣ n ∧ 19 < q ∧ 5 ∣ q + 1 ∧
      r.Prime ∧ s.Prime ∧ r ≠ s ∧ 2097152 ∣ r - 1 ∧ 2097152 ∣ s - 1 ∧ r * s ∣ 2 ^ padicValNat 2 n + 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ∣ n ∧ x < y ∧ x ∣ y + 1) q r ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ∣ n ∧ x < y ∧ x ∣ y + 1) 7 s) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2.H3 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max A B, ?_⟩
  intro n h iff3 he hm h5 h7 h19 hw
  obtain ⟨q,hq,hqn,hbig,hq5⟩ := hw
  have hn0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬2 ≤ n.factorization r := fun hh =>
      hr3 ((iff3 r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hp,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ))
  have hd : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have mem {p : ℕ} (pr : p.Prime) (dvd : p ∣ n) (lt : 3 < p) : p ∈ P := by
    have pf := Nat.mem_primeFactors.mpr ⟨pr,dvd,hn0⟩
    simp [P,pf,show p ≠ 2 by omega,show p ≠ 3 by omega]
  obtain ⟨r,hr,dr,qr⟩ := reach_seed hp h.2 hd E q (mem hq hqn (by omega)) (by omega) (by omega)
  obtain ⟨s,hs',ds,ps⟩ := reach_seed hp h.2 hd E 7 (mem (by decide) h7 (by decide)) (by decide) (by decide)
  have pos := Nat.prime_two.factorization_pos_of_dvd hn0
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at pos
  have mr := prime_pow_add_one_dvd_pow2 pos hm hr dr
  have ms := prime_pow_add_one_dvd_pow2 pos hm hs' ds
  by_cases eq : r = s
  · subst s
    exact (ha n h iff3 he hm h5 h7 h19 ⟨q,r,hq,hqn,hbig,hq5,hr,mr,dr,qr,ps⟩).trans (le_max_left _ _)
  · have prod := (Nat.coprime_primes hr hs').mpr eq |>.mul_dvd_of_dvd_of_dvd dr ds
    exact (hb n h iff3 he hm h5 h7 h19 ⟨q,r,s,hq,hqn,hbig,hq5,hr,hs',eq,mr,ms,prod,qr,ps⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H3_R2
