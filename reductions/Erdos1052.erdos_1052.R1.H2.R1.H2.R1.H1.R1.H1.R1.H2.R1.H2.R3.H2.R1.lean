import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3

/-!
# The repeated prime power supplying 7933

Its multiplicative order modulo 7933 either has a factor 661, which must
divide the exponent, or divides 12. In the second case there are nine
base residues giving minus one. Below one million the short shift and
the available factors of the unitary product leave four primes. Three
of their shifts force additional powers in the repeated part.

The exact source classification is due to @ChristFollower873461 (#44671).
We use @adammcarter's unitary product identity (#619) and @sanchan's
25000 lower bound for repeated primes. Desk notes by @defvs and @denversasha
give the order parity and individual supplier exclusions. @ChristFollower873461
identified the 845881 shift and the exponent obstruction at 45097357.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1

private theorem neg_one_of_shift {q e : ℕ} (h : 7933 ∣ 1 + q^e) :
    (q : ZMod 7933)^e = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff (1 + q ^ e) 7933).2 h
  push_cast at hz
  linear_combination hz

set_option maxRecDepth 16000 in
private theorem period_twelve {q e : ℕ} (he : 0 < e) (h661 : ¬ 661 ∣ e)
    (h : 7933 ∣ 1 + q ^ e) : (q : ZMod 7933) ^ 12 = 1 := by
  let : Fact (Nat.Prime 7933) := ⟨by norm_num⟩
  let x : ZMod 7933 := q
  have hx : x ^ e = -1 := neg_one_of_shift h
  have hx0 : x ≠ 0 := by
    rintro h0
    rw [h0, zero_pow he.ne'] at hx
    exact (by decide : (0 : ZMod 7933) ≠ -1) hx
  have hgroup : orderOf x ∣ 12 * 661 := by
    rw [show 12 * 661 = 7933 - 1 by decide]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  have htwice : orderOf x ∣ e * 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hx]; norm_num)
  have hcop : (orderOf x).Coprime 661 := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 661)).2
    intro hd
    have := hd.trans htwice
    omega
  exact orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_right hgroup)

/-- The residue is paired with its least positive exponent giving minus one. -/
private theorem small_order {q e : ℕ} (h12 : (q : ZMod 7933)^12 = 1)
    (h : 7933 ∣ 1 + q ^ e) :
    ∃ t ∈ ([(7932,1),(2950,2),(4983,2),(2006,3),(5928,3),
        (318,6),(3268,6),(4665,6),(7615,6)] : List (ℕ × ℕ)),
      q % 7933 = t.1 ∧ e % (2*t.2) = t.2 := by
  let : Fact (Nat.Prime 7933) := ⟨by norm_num⟩
  have hneg := neg_one_of_shift h
  let R : List ℕ := [1,318,2005,2006,2950,3268,4665,4983,5927,5928,7615,7932]
  let U : Finset (ZMod 7933) := (R.map (fun r : ℕ => (r : ZMod 7933))).toFinset
  let V := Polynomial.nthRootsFinset 12 (1 : ZMod 7933)
  have hU : U ⊆ V := by
    intro x hx
    have hm : ∃ r ∈ R, (r : ZMod 7933) = x := by
      simpa only [U, List.mem_toFinset, List.mem_map] using hx
    obtain ⟨r, hr, rfl⟩ := hm
    exact (Polynomial.mem_nthRootsFinset (by decide : 0 < 12) _).2
      ((by decide : ∀ r ∈ R, (r : ZMod 7933)^12 = 1) r hr)
  have hV : V.card ≤ 12 := by
    dsimp only [V]
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 12 (1 : ZMod 7933))
  have hUV : U = V := Finset.eq_of_subset_of_card_le hU
    (hV.trans (by decide : 12 ≤ U.card))
  have hq : (q : ZMod 7933) ∈ U := hUV ▸ (Polynomial.mem_nthRootsFinset (by decide) _).2 h12
  have hmem : ∃ r ∈ R, (r : ZMod 7933) = (q : ZMod 7933) := by
    simpa only [U, List.mem_toFinset, List.mem_map] using hq
  obtain ⟨r, hr, hrq⟩ := hmem
  have hrlt := (by decide : ∀ u ∈ R, u < 7933) r hr
  have hrem : q % 7933 = r := by
    simpa [Nat.mod_eq_of_lt hrlt] using (ZMod.natCast_eq_natCast_iff' q r 7933).mp hrq.symm
  have hmod : (r : ZMod 7933) ^ (e % 12) = -1 := by
    have hp : (q : ZMod 7933)^e = (q : ZMod 7933)^(e%12) := by
      conv_lhs => rw [← Nat.mod_add_div e 12]
      rw [pow_add,pow_mul,h12,one_pow,mul_one]
    rwa [hrq, ← hp]
  let T : List (ℕ × ℕ) := [(7932,1),(2950,2),(4983,2),(2006,3),(5928,3),
        (318,6),(3268,6),(4665,6),(7615,6)]
  have tab : ∀ r ∈ R, ∀ j : Fin 12, (r : ZMod 7933) ^ (j : ℕ) = -1 →
      ∃ t ∈ T, r = t.1 ∧ j.val % (2*t.2) = t.2 ∧ 2*t.2 ∣ 12 := by decide
  obtain ⟨t,ht,hrt,het,hdt⟩ := tab r hr ⟨e%12,Nat.mod_lt _ (by decide)⟩ hmod
  exact ⟨t,ht,hrem.trans hrt,by simpa only [Nat.mod_mod_of_dvd _ hdt] using het⟩

private theorem shift_dvd {q e d : ℕ} (hm : e % (2*d) = d) :
    1 + q^d ∣ 1 + q^e := by
  have he := Nat.mod_add_div e (2*d)
  rw [hm] at he
  have heq : e = d * (2 * (e/(2*d)) + 1) := by nlinarith only [he]
  rw [heq, pow_mul]
  have hodd : Odd (2 * (e/(2*d)) + 1) := ⟨e/(2*d), rfl⟩
  simpa only [one_pow, add_comm] using hodd.nat_add_dvd_pow_add_pow (q^d) 1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- The individual-factor bound from @sanchan's 19423 reduction. -/
private theorem thin_lower {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hthin : ∏ z ∈ S, (1 + 5/(z : ℚ)) ≤ 5001/5000) {q : ℕ} (hq : q ∈ S) :
    25000 ≤ q := by
  have hone : ∏ w ∈ ({q} : Finset ℕ), (1 + 5/(w : ℚ)) ≤ ∏ w ∈ S, (1 + 5/(w : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hq)
      (fun w _ => by positivity) (fun w _ _ => by
        have : (0 : ℚ) ≤ 5/(w : ℚ) := by positivity
        linarith)
  rw [Finset.prod_singleton] at hone
  have hpos : 0 < (q : ℚ) := by exact_mod_cast ((hS q).mp hq).1.pos
  have ht : (5 : ℚ)/q ≤ 1/5000 := by linarith
  have hh := (div_le_iff₀ hpos).mp ht
  exact_mod_cast (show (25000 : ℚ) ≤ q by linarith)

private theorem shift_divides {n p b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hb : b.Coprime 2) (hd : b ∣ 1+p^n.factorization p) :
    b ∣ n := by
  apply hb.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn]
  exact hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x^n.factorization x) hp)

/-- Distinct source components contribute independently in the unitary product. -/
private theorem double_receipt {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p ≠ q)
    (hr : r.Coprime 2) (ha : r ∣ 1+p^n.factorization p) (hb : r ∣ 1+q^n.factorization q) :
    r^2 ∣ n := by
  let f (x : ℕ) := 1+x^n.factorization x
  have hq' : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hpq.symm,hq⟩
  have hrest := hb.trans (Finset.dvd_prod_of_mem f hq')
  apply (hr.pow_left 2).dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f hp, pow_two]
  exact Nat.mul_dvd_mul ha hrest

private theorem avoid_primes {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hthin : ∏ z ∈ S, (1 + 5/(z : ℚ)) ≤ 5001/5000)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 5057 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hq : q ∈ n.primeFactors) (hlo : 25000 ≤ q) :
    ∀ r ∈ ([3,5,7,11,13,17,29,37,41,43,53,59,61,73,79,97,101,181,197,
      211,269,293,353,709,1297,1733,2503,2683,3121,4513] : List ℕ), ¬r ∣ 1+q^n.factorization q := by
  let B : List ℕ := [3,5,7,11,13,17,29,37,41,43,53,59,61,73,79,97,101,181,197,
      211,269,293,353,709,1297,1733,2503,2683,3121,4513]
  have single : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p < 25000 → ¬p^2 ∣ n := by
    intro p hpp hp2 hlt hd
    exact (Nat.not_le_of_gt hlt) (thin_lower hS hthin ((hS p).2 ⟨hpp,hp2,hd⟩))
  have used {r s : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrb : r < 25000)
      (hs : s.Prime) (hs2 : s ≠ 2) (hsb : s < 25000) (hsn : s ∣ n) (hrs : r ∣ 1+s)
      (hd : r ∣ 1+q^n.factorization q) : False := by
    have hspos := (hs.dvd_iff_one_le_factorization hn.2.ne').mp hsn
    have hss := mt (hs.pow_dvd_iff_le_factorization hn.2.ne').mpr (single hs hs2 hsb)
    have hes : n.factorization s = 1 := by omega
    exact single hr hr2 hrb (double_receipt hn (Nat.mem_primeFactors.mpr ⟨hs,hsn,hn.2.ne'⟩) hq
      (by omega) (Nat.coprime_two_right.mpr (hr.odd_of_ne_two hr2))
      (by simpa [hes] using hrs) hd)
  intro r hr hd
  have info : ∀ r ∈ B, r.Prime ∧ r.Coprime 2 ∧ r < 5057 ∧
      r ≠ 2 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607 ∧ r ≠ 3967 := by
    simp only [B, List.forall_mem_cons]
    repeat' apply And.intro
    all_goals norm_num1 <;> decide
  obtain ⟨hp,hc,hlt,h2,h19',h31',h223',h607',h3967'⟩ := info r hr
  have hh := hsmall r hp (shift_divides hn hq hc hd) hlt
  have hcases : r=3 ∨ r=5 ∨ r=7 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact used hp (by decide) (by decide) (by norm_num) (by decide) (by decide) h5 (by decide) hd
  · exact used hp (by decide) (by decide) (by norm_num) (by decide) (by decide) h19 (by decide) hd
  · exact used hp (by decide) (by decide) (by norm_num) (by decide) (by decide) h223 (by decide) hd

/- Check all 127 possible quotients on the nine progressions. For each excluded
prime the table finds a small divisor of the appropriate odd-multiple shift. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem finite_sieve {q : ℕ} {t : ℕ × ℕ}
    (ht : t ∈ ([(7932,1),(2950,2),(4983,2),(2006,3),(5928,3),
      (318,6),(3268,6),(4665,6),(7615,6)] : List (ℕ × ℕ)))
    (hq : q.Prime) (hlo : 25000 ≤ q) (hhi : q ≤ 1000000) (hr : q % 7933 = t.1)
    (avoid : ∀ r ∈ ([3,5,7,11,13,17,29,37,41,43,53,59,61,73,79,97,101,181,197,
      211,269,293,353,709,1297,1733,2503,2683,3121,4513] : List ℕ), ¬r ∣ 1+q^t.2) :
    (q,t.2) ∈ ([(63463,1),(612847,3),(845881,2),(893161,6)] : List (ℕ × ℕ)) := by
  let T : List (ℕ × ℕ) := [(7932,1),(2950,2),(4983,2),(2006,3),(5928,3),
      (318,6),(3268,6),(4665,6),(7615,6)]
  let B : List ℕ := [3,5,7,11,13,17,29,37,41,43,53,59,61,73,79,97,101,181,197,
      211,269,293,353,709,1297,1733,2503,2683,3121,4513]
  let E : List (ℕ × ℕ) := [(63463,1),(612847,3),(845881,2),(893161,6)]
  -- Nonzero entries witness a proper divisor of the candidate or a forbidden
  -- prime divisor of its shift. The index in each row is the quotient by 7933.
  let rows : List ((ℕ × ℕ) × List ℕ) := [
      ((7932,1),
        [0,0,0,3,2,11,2,0,2,3,2,5,2,17,2,3,2,7,2,29,2,3,2,3,2,
         239,2,3,2,331,2,5,2,3,2,277,2,487,2,3,2,5,2,11,2,3,2,13,2,11,
         2,3,2,443,2,71,2,3,2,7,2,5,2,3,2,3,2,257,2,3,2,5,2,7,2,
         3,2,19,2,23,2,3,2,43,2,43,2,3,2,101,2,5,2,3,2,3,2,7,2,3,
         2,5,2,263,2,3,2,47,2,151,2,3,2,3,2,7,2,3,2,3,2,5,2,3,2,
         13,0]),
      ((2950,2),
        [0,0,0,23,2,3,2,29,2,7,2,3,2,37,2,5,2,3,2,239,2,11,2,3,2,
         5,2,17,2,3,2,191,2,1733,2,3,2,7,2,547,2,3,2,11,2,5,2,3,2,23,
         2,7,2,3,2,5,2,67,2,3,2,13,2,97,2,3,2,197,2,353,2,3,2,29,2,
         5,2,3,2,7,2,283,2,3,2,5,2,11,2,3,2,5,2,7,2,3,2,197,2,5,
         2,3,2,229,2,5,2,3,2,11,2,137,2,3,2,5,2,257,2,3,2,7,2,19,2,
         3,0]),
      ((4983,2),
        [0,0,0,2,5,2,3,2,5,2,5,2,3,2,5,2,13,2,3,2,5,2,11,2,3,
         2,41,2,19,2,3,2,7,2,5,2,3,2,5,2,17,2,3,2,5,2,7,2,3,2,
         193,2,89,2,3,2,457,2,59,2,3,2,691,2,5,2,3,2,13,2,5,2,3,2,5,
         2,43,2,3,2,31,2,3121,2,3,2,79,2,7,2,3,2,29,2,5,2,3,2,409,2,
         29,2,3,2,5,2,0,2,3,2,11,2,4513,2,3,2,7,2,929,2,3,2,331,2,5,
         2,0]),
      ((2006,3),
        [0,0,0,5,2,7,2,3,2,11,2,5,2,3,2,3,2,17,2,3,2,3,2,5,2,
         3,2,103,2,13,2,3,2,5,2,19,2,3,2,3,2,73,2,3,2,29,2,7,2,3,
         2,17,2,5,2,3,2,71,2,31,2,3,2,5,2,53,2,3,2,47,2,37,2,3,2,
         7,2,0,2,3,2,13,2,5,2,3,2,67,2,7,2,3,2,5,2,157,2,3,2,43,
         2,173,2,3,2,757,2,13,2,3,2,19,2,5,2,3,2,7,2,11,2,3,2,5,2,
         229,0]),
      ((5928,3),
        [0,0,0,3,2,127,2,41,2,3,2,7,2,13,2,3,2,11,2,5,2,3,2,31,2,
         7,2,3,2,5,2,43,2,3,2,3,2,61,2,3,2,67,2,23,2,3,2,3,2,5,
         2,3,2,7,2,11,2,3,2,5,2,11,2,3,2,13,2,7,2,3,2,37,2,7,2,
         3,2,3,2,5,2,3,2,11,2,31,2,3,2,5,2,13,2,3,2,7,2,107,2,3,
         2,73,2,271,2,3,2,223,2,5,2,3,2,3,2,7,2,3,2,5,2,17,2,3,2,
         3,0]),
      ((318,6),
        [0,0,0,0,2,5,2,17,2,3,2,13,2,31,2,3,2,11,2,5,2,3,2,7,2,
         271,2,3,2,5,2,13,2,3,2,137,2,7,2,3,2,17,2,107,2,3,2,103,2,5,
         2,3,2,17,2,79,2,3,2,5,2,11,2,3,2,7,2,19,2,3,2,13,2,5,2,
         3,2,43,2,5,2,3,2,11,2,67,2,3,2,5,2,487,2,3,2,109,2,239,2,3,
         2,61,2,41,2,3,2,7,2,5,2,3,2,23,2,13,2,3,2,5,2,7,2,3,2,
         5,2]),
      ((3268,6),
        [0,0,0,5,2,3,2,13,2,5,2,3,2,5,2,5,2,3,2,5,2,59,2,3,2,
         7,2,11,2,3,2,211,2,13,2,3,2,449,2,5,2,3,2,43,2,337,2,3,2,5,
         2,37,2,3,2,5,2,19,2,3,2,197,2,17,2,3,2,7,2,5,2,3,2,47,2,
         67,2,3,2,5,2,7,2,3,2,13,2,31,2,3,2,83,2,11,2,3,2,17,2,5,
         2,3,2,5,2,5,2,3,2,5,2,13,2,3,2,11,2,103,2,3,2,227,2,7,2,
         3,0]),
      ((4665,6),
        [0,0,0,2,17,2,3,2,193,2,5,2,3,2,5,2,7,2,3,2,5,2,29,2,3,
         2,5,2,709,2,3,2,97,2,89,2,3,2,11,2,5,2,3,2,7,2,599,2,3,2,
         5,2,13,2,3,2,19,2,7,2,3,2,13,2,41,2,3,2,13,2,5,2,3,2,83,
         2,5,2,3,2,5,2,11,2,3,2,7,2,103,2,3,2,61,2,19,2,3,2,31,2,
         5,2,3,2,11,2,17,2,3,2,5,2,0,2,3,2,179,2,17,2,3,2,13,2,5,
         2,0]),
      ((7615,6),
        [0,0,0,2,7,2,5,2,3,2,5,2,13,2,3,2,83,2,7,2,3,2,13,2,23,
         2,3,2,37,2,5,2,3,2,463,2,101,2,3,2,5,2,13,2,3,2,7,2,11,2,
         3,2,53,2,5,2,3,2,13,2,5,2,3,2,311,2,13,2,3,2,5,2,37,2,3,
         2,5,2,41,2,3,2,17,2,19,2,3,2,7,2,5,2,3,2,43,2,59,2,3,2,
         5,2,7,2,3,2,823,2,269,2,3,2,13,2,11,2,3,2,13,2,5,2,3,2,29,
         2,0])]
  have cover : ∀ s ∈ T, ∃ row ∈ rows, row.1 = s := by decide
  have checked : ∀ row ∈ rows, ∀ k : Fin 127,
      let p := row.1.1 + 7933 * k.val
      let w := row.2.getD k.val 0
      p < 25000 ∨ 1000000 < p ∨ (p,row.1.2) ∈ E ∨
        (1 < w ∧ w < p ∧ w ∣ p) ∨ (w ∈ B ∧ w ∣ 1+p^row.1.2) := by
    simp only [rows, List.forall_mem_cons]
    repeat' apply And.intro
    all_goals decide +kernel
  obtain ⟨row,hm,hrow⟩ := cover t ht
  have hqeq : t.1 + 7933*(q/7933) = q := hr ▸ Nat.mod_add_div q 7933
  have test := checked row hm ⟨q/7933,by omega⟩
  dsimp only at test
  rw [hrow,hqeq] at test
  rcases test with tooSmall | tooLarge | good | ⟨h1, hlt, hd⟩ | ⟨hb, hd⟩
  · omega
  · omega
  · exact good
  · rcases (Nat.dvd_prime hq).mp hd with hw | hw <;> omega
  · exact (avoid _ hb hd).elim

/-- Each forbidden divisor excludes one dyadic class of the exponent at r.
Covering every nonzero residue modulo k forces its full kth power into n. -/
private theorem lift_component {n q d r k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hs : 1+q^d ∣ 1+q^n.factorization q)
    (hr : r.Prime) (hrc : r.Coprime 2) (hrd : r ∣ 1+q^d) (hk : 0 < k)
    (bad : ∀ b ∈ ([9,13,17,59,83,89,97,193,277,293,1873,4129] : List ℕ), ¬ b ∣ n)
    (steps : List (ℕ × ℕ))
    (checked : ∀ w ∈ steps, w.2 ∈ ([9,13,17,59,83,89,97,193,277,293,1873,4129] : List ℕ) ∧
      w.2.Coprime 2 ∧ w.2 ∣ 1+r^w.1 ∧ 2*w.1 ∣ k)
    (cover : ∀ j : Fin k, j.val ≠ 0 → ∃ w ∈ steps, j.val % (2*w.1) = w.1) : r^k ∣ n := by
  have hrn := shift_divides hn hq hrc (hrd.trans hs)
  have hrmem := Nat.mem_primeFactors.mpr ⟨hr,hrn,hn.2.ne'⟩
  have hpos := (hr.dvd_iff_one_le_factorization hn.2.ne').mp hrn
  apply (hr.pow_dvd_iff_le_factorization hn.2.ne').2
  apply Nat.le_of_dvd (by omega)
  apply Nat.dvd_of_mod_eq_zero
  by_contra hmod
  obtain ⟨w,hw,hm⟩ := cover ⟨n.factorization r % k, Nat.mod_lt _ hk⟩ hmod
  obtain ⟨hbad,hcop,hdiv,hk'⟩ := checked w hw
  have he : n.factorization r % (2*w.1) = w.1 := by
    simpa only [Nat.mod_mod_of_dvd _ hk'] using hm
  exact bad _ hbad (shift_divides hn hrmem hcop (hdiv.trans (shift_dvd he)))

private theorem forbidden_levels {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hthin : ∏ z ∈ S, (1 + 5/(z : ℚ)) ≤ 5001/5000)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 5057 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967) :
    ∀ b ∈ ([9,13,17,59,83,89,97,193,277,293,1873,4129] : List ℕ), ¬ b ∣ n := by
  intro b hb hd
  by_cases h9 : b = 9
  · subst b
    have h3 := thin_lower hS hthin ((hS 3).2 ⟨by norm_num, by decide, hd⟩)
    omega
  · have info : ∀ b ∈ ([9,13,17,59,83,89,97,193,277,293,1873,4129] : List ℕ), b ≠ 9 →
        b.Prime ∧ b < 5057 ∧ b ≠ 2 ∧ b ≠ 3 ∧ b ≠ 5 ∧ b ≠ 7 ∧ b ≠ 19 ∧ b ≠ 31 ∧
          b ≠ 223 ∧ b ≠ 607 ∧ b ≠ 3967 := by
      simp only [List.forall_mem_cons]
      repeat' apply And.intro
      all_goals norm_num
    obtain ⟨hprime,hlt,ha,hb',hc,hd',he,hf,hg,hh,hi⟩ := info b hb h9
    have := hsmall b hprime hd hlt
    omega

/-- Compulsory prime powers in the three shifts with nontrivial odd cofactors. -/
private theorem exceptional_components {n q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hm : n.factorization q % (2*d) = d)
    (hpair : (q,d) ∈ ([(63463,1),(612847,3),(845881,2),(893161,6)] : List (ℕ × ℕ)))
    (bad : ∀ b ∈ ([9,13,17,59,83,89,97,193,277,293,1873,4129] : List ℕ), ¬b ∣ n) :
    (q=63463 ∧ n.factorization q % 2=1) ∨
    (q=612847 ∧ n.factorization q % 6=3 ∧ 38303^64 ∣ n ∧ 47344111^2 ∣ n) ∨
    (q=845881 ∧ n.factorization q % 4=2 ∧ 45097357^4 ∣ n) ∨
    (q=893161 ∧ n.factorization q % 12=6 ∧ 41333^16 ∣ n ∧ 9650117^2 ∣ n) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
  rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl, hm⟩
  · refine Or.inr (Or.inl ⟨rfl,hm,?_,?_⟩)
    · exact lift_component hn hq (shift_dvd hm) (by norm_num) (by decide) (by decide)
        (by decide) bad [(1,9),(2,13),(4,17),(8,97),(16,4129),(32,193)]
        (by decide +kernel) (by decide +kernel)
    · exact lift_component hn hq (shift_dvd hm) (by norm_num) (by decide) (by decide)
        (by decide) bad [(1,293)] (by decide) (by decide)
  · refine Or.inr (Or.inr (Or.inl ⟨rfl,hm,?_⟩))
    exact lift_component hn hq (shift_dvd hm) (by norm_num) (by decide) (by decide)
      (by decide) bad [(1,59),(2,1873)] (by decide) (by decide)
  · refine Or.inr (Or.inr (Or.inr ⟨rfl,hm,?_,?_⟩))
    · exact lift_component hn hq (shift_dvd hm) (by norm_num) (by decide) (by decide)
        (by decide) bad [(1,83),(2,277),(4,89),(8,17)] (by decide) (by decide)
    · exact lift_component hn hq (shift_dvd hm) (by norm_num) (by decide) (by decide)
        (by decide) bad [(1,17)] (by decide) (by decide)

/-- The large-order supplier has exponent divisible by 661. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    ¬ 8191 ∣ n → 7933 ∣ n →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      ¬ 4 ∣ n.factorization q ∧ 7933 ∣ 1 + q^n.factorization q ∧
      25000 ≤ q ∧ (q : ZMod 7933)^12 ≠ 1 ∧ 661 ∣ n.factorization q) →
    padicValNat 2 n ≤ A

/-- The small-order supplier exceeds one million and lies on a specified progression. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    ¬ 8191 ∣ n → 7933 ∣ n →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      ¬ 4 ∣ n.factorization q ∧ 7933 ∣ 1 + q^n.factorization q ∧
      1000000 < q ∧ ∃ t ∈ ([(7932,1),(2950,2),(4983,2),(2006,3),(5928,3),
        (318,6),(3268,6),(4665,6),(7615,6)] : List (ℕ × ℕ)),
        q % 7933 = t.1 ∧ n.factorization q % (2*t.2) = t.2) →
    padicValNat 2 n ≤ A

/-- The four small suppliers, with the powers forced by their short shifts. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    ¬ 8191 ∣ n → 7933 ∣ n →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      ¬ 4 ∣ n.factorization q ∧ 7933 ∣ 1 + q^n.factorization q ∧
      ((q=63463 ∧ n.factorization q % 2=1) ∨
       (q=612847 ∧ n.factorization q % 6=3 ∧ 38303^64 ∣ n ∧ 47344111^2 ∣ n) ∨
       (q=845881 ∧ n.factorization q % 4=2 ∧ 45097357^4 ∣ n) ∨
       (q=893161 ∧ n.factorization q % 12=6 ∧ 41333^16 ∣ n ∧ 9650117^2 ∣ n))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h3967
    h48 hthin h8191 h7933 hreceipt
  obtain ⟨q,hq,hq2,he,hfour,hdiv⟩ := hreceipt
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hqS := (hS q).2 ⟨hprime,hq2,(hprime.pow_dvd_iff_le_factorization hn.2.ne').2 he⟩
  have hlo := thin_lower hS hthin hqS
  by_cases h12 : (q : ZMod 7933)^12 = 1
  · obtain ⟨t,ht,hr,hm⟩ := small_order h12 hdiv
    by_cases hcut : 1000000 < q
    · apply le_trans _ (le_trans (le_max_left B C) (le_max_right A (max B C)))
      exact hB n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h3967
        h48 hthin h8191 h7933 ⟨q,hq,hq2,he,hfour,hdiv,hcut,t,ht,hr,hm⟩
    · have havoid := avoid_primes hn hS hthin hsmall h5 h19 h223 hq hlo
      have hshort := shift_dvd (q := q) hm
      have hpairs := finite_sieve ht hprime hlo (Nat.le_of_not_gt hcut) hr
        (fun r hmem hd => havoid r hmem (hd.trans hshort))
      have hex := exceptional_components hn hq hm hpairs (forbidden_levels hS hthin hsmall)
      apply le_trans _ (le_trans (le_max_right B C) (le_max_right A (max B C)))
      exact hC n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h3967
        h48 hthin h8191 h7933 ⟨q,hq,hq2,he,hfour,hdiv,hex⟩
  · have h661 : 661 ∣ n.factorization q := by
      by_contra hc
      exact h12 (period_twelve ((by decide : 0 < 2).trans_le he) hc hdiv)
    apply le_trans _ (le_max_left A (max B C))
    exact hA n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h3967
      h48 hthin h8191 h7933 ⟨q,hq,hq2,he,hfour,hdiv,hlo,h12,h661⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1
