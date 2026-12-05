import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1_H1_R2

/-!
Under the parent hypotheses write the binary exponent as 2m with m odd.
If n has exactly two repeated odd
primes and a prime d dividing m is five or seven modulo eight, then d = 7 and
the repeated primes are 29 and 113. In this case 7 divides m exactly once,
neither 3 nor 113 divides m, and a simple prime at least 463 supplies 29.

The Aurifeuillean factors and order lemmas below follow @jakubkrcmar's R2.H2.R5
(PR 42006), which credits @Progren and @adammcarter. The bound 5251 on the
smaller repeated prime is due to @CBaquero. We combine it with a second
product bound, a finite order sieve, and exclusions from individual component
sums. FactorDB supplied seed factors for d = 199 and 373. Their primality and
divisibility are checked below, using @Pixelstorm44's Lucas certificate code.
The parent reduction is due to @proxical (PR 69425).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)


private theorem four_pow_odd_add_one_mod25 (k : ℕ) :
    (4 ^ (2 * k + 1) + 1) % 25 = (5 * (2 * k + 1)) % 25 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : 4 ^ (2 * (k + 1) + 1) + 1 = 16 * (4 ^ (2 * k + 1) + 1) - 15 := by
      have h1 : 4 ^ (2 * (k + 1) + 1) = 16 * 4 ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
        ring
      omega
    have hge : 15 ≤ 16 * (4 ^ (2 * k + 1) + 1) := by
      have : 1 ≤ 4 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    omega

private lemma not_dvd_25_two_pow_two_mul {d : ℕ} (hd : d % 2 = 1) (hd5 : ¬ 5 ∣ d) :
    ¬ 25 ∣ 2 ^ (2 * d) + 1 := by
  have hk : d = 2 * (d / 2) + 1 := by omega
  have h4 : 2 ^ (2 * d) = 4 ^ d := by
    rw [pow_mul]
    norm_num
  rw [h4, hk]
  intro h25
  have hmod : (4 ^ (2 * (d / 2) + 1) + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd h25
  rw [four_pow_odd_add_one_mod25] at hmod
  have : 5 ∣ 2 * (d / 2) + 1 := by omega
  rw [← hk] at this
  exact hd5 this

private lemma two_pow_mod3 (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    split_ifs at ih ⊢ <;> omega

private lemma two_pow_mod5 (n : ℕ) :
    2 ^ n % 5 = match n % 4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h, Nat.add_mod]

private lemma aurifeuillean_prod (k : ℕ) :
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) =
      2 ^ (2 * (2 * k + 1)) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  zify [show 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 by omega]
  have hsq : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  have h2d : (2 : ℤ) ^ (2 * (2 * k + 1)) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
    rw [mul_comm, pow_mul]
  linarith [hsq, h2d]

private lemma aurifeuillean_coprime (k : ℕ) :
    Nat.Coprime (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) := by
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLodd : L % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hpg : (Nat.gcd L M).minFac ∣ Nat.gcd L M := Nat.minFac_dvd _
  have hpL : (Nat.gcd L M).minFac ∣ L := hpg.trans (Nat.gcd_dvd_left L M)
  have hpM : (Nat.gcd L M).minFac ∣ M := hpg.trans (Nat.gcd_dvd_right L M)
  have hsub : M - L = 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    omega
  have hp2 : (Nat.gcd L M).minFac ∣ 2 ^ (k + 2) := by
    rw [← hsub]
    exact Nat.dvd_sub hpM hpL
  have hq2 : (Nat.gcd L M).minFac = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)
  rw [hq2] at hpL
  omega

private theorem two_factor_primes {d : ℕ} (hd : d.Prime) (hd5 : d ≠ 5)
    (h8 : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ p q : ℕ, p ≠ q ∧
      (p.Prime ∧ p % 3 = 2 ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ∣ 2 ^ (2 * d) + 1) ∧
      (q.Prime ∧ q % 3 = 2 ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ 2 ^ (2 * d) + 1) := by
  have hdo : d % 2 = 1 := by omega
  have hnd25 : ¬ 25 ∣ 2 ^ (2 * d) + 1 := by
    apply not_dvd_25_two_pow_two_mul hdo
    intro h5d
    exact hd5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hd).mp h5d).symm
  set k := d / 2
  have hdk : d = 2 * k + 1 := by omega
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hLM : L * M = 2 ^ (2 * d) + 1 := by rw [hdk]; exact aurifeuillean_prod k
  have hcop : Nat.Coprime L M := aurifeuillean_coprime k
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLodd : L % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  have hModd : M % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  -- Construct coprime odd numbers A, B dividing 2^(2d)+1, neither divisible by 5, both ≡ 2 (mod 3).
  have hAB : ∃ A B : ℕ, A ∣ L ∧ B ∣ M ∧ A % 3 = 2 ∧ B % 3 = 2 ∧ ¬ 5 ∣ A ∧ ¬ 5 ∣ B := by
    have hm3d : 2 ^ (2 * k + 1) % 3 = 2 := by rw [two_pow_mod3]; simp
    rcases h8 with h8 | h8
    · -- d ≡ 5 (mod 8) => k ≡ 2 (mod 4), k + 1 ≡ 3 (mod 4)
      have hm3k : 2 ^ (k + 1) % 3 = 2 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hm5d : 2 ^ (2 * k + 1) % 5 = 2 := by
        rw [two_pow_mod5, show (2 * k + 1) % 4 = 1 by omega]; rfl
      have hm5k : 2 ^ (k + 1) % 5 = 3 := by
        rw [two_pow_mod5, show (k + 1) % 4 = 3 by omega]; rfl
      have hL5 : 5 ∣ L := by omega
      have hL3 : L % 3 = 1 := by omega
      have hM3 : M % 3 = 2 := by omega
      refine ⟨L / 5, M, Nat.div_dvd_of_dvd hL5, dvd_refl M, ?_, hM3, ?_, ?_⟩
      · have h5q : 5 * (L / 5) = L := Nat.mul_div_cancel' hL5
        omega
      · intro h5A
        apply hnd25
        rw [← hLM]
        have h25L : 25 ∣ L := by
          obtain ⟨t, ht⟩ := h5A
          refine ⟨t, ?_⟩
          have h5q : 5 * (L / 5) = L := Nat.mul_div_cancel' hL5
          omega
        exact h25L.mul_right M
      · intro h5M
        apply hnd25
        rw [← hLM]
        exact mul_dvd_mul hL5 h5M
    · -- d ≡ 7 (mod 8) => k ≡ 3 (mod 4), k + 1 ≡ 0 (mod 4)
      have hm3k : 2 ^ (k + 1) % 3 = 1 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hm5d : 2 ^ (2 * k + 1) % 5 = 3 := by
        rw [two_pow_mod5, show (2 * k + 1) % 4 = 3 by omega]; rfl
      have hm5k : 2 ^ (k + 1) % 5 = 1 := by
        rw [two_pow_mod5, show (k + 1) % 4 = 0 by omega]; rfl
      have hM5 : 5 ∣ M := by omega
      have hL3 : L % 3 = 2 := by omega
      have hM3 : M % 3 = 1 := by omega
      refine ⟨L, M / 5, dvd_refl L, Nat.div_dvd_of_dvd hM5, hL3, ?_, ?_, ?_⟩
      · have h5q : 5 * (M / 5) = M := Nat.mul_div_cancel' hM5
        omega
      · intro h5L
        apply hnd25
        rw [← hLM]
        exact mul_dvd_mul h5L hM5
      · intro h5B
        apply hnd25
        rw [← hLM]
        have h25M : 25 ∣ M := by
          obtain ⟨t, ht⟩ := h5B
          refine ⟨t, ?_⟩
          have h5q : 5 * (M / 5) = M := Nat.mul_div_cancel' hM5
          omega
        exact h25M.mul_left L
  obtain ⟨A, B, hAL, hBM, hA3, hB3, hA5, hB5⟩ := hAB
  obtain ⟨p1, hp1, hp1A, hp13⟩ := exists_prime_mod3 A hA3
  obtain ⟨p2, hp2, hp2B, hp23⟩ := exists_prime_mod3 B hB3
  have hp1L : p1 ∣ L := hp1A.trans hAL
  have hp2M : p2 ∣ M := hp2B.trans hBM
  have hp1ne2 : p1 ≠ 2 := by rintro rfl; omega
  have hp2ne2 : p2 ≠ 2 := by rintro rfl; omega
  have hp1ne5 : p1 ≠ 5 := by rintro rfl; exact hA5 hp1A
  have hp2ne5 : p2 ≠ 5 := by rintro rfl; exact hB5 hp2B
  have hp1ne : p1 ≠ p2 := by
    rintro rfl
    have h1 : p1 ∣ Nat.gcd L M := Nat.dvd_gcd hp1L hp2M
    rw [hcop.gcd_eq_one] at h1
    exact hp1.not_dvd_one h1
  refine ⟨p1, p2, hp1ne, ⟨hp1, hp13, hp1ne2, hp1ne5, ?_⟩, ⟨hp2, hp23, hp2ne2, hp2ne5, ?_⟩⟩
  · rw [← hLM]
    exact hp1L.mul_right M
  · rw [← hLM]
    exact hp2M.mul_left L

private theorem twice_dvd_iff {q s : ℕ} (hs : Odd s) :
    q ∣ (2 : ℕ) ^ (2 * s) + 1 ↔ (-4 : ZMod q) ^ s = 1 := by
  have hnat : (2 : ℕ) ^ (2 * s) = 4 ^ s := by rw [pow_mul]; norm_num
  rw [hnat, hs.neg_pow (4 : ZMod q)]
  constructor
  · intro hd
    have hz : (4 : ZMod q) ^ s + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
        (ZMod.natCast_eq_zero_iff _ q).mpr hd
    linear_combination -hz
  · intro hz
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast
    linear_combination -hz

private theorem exact_orders {q d : ℕ} (hd : d.Prime) (hdo : Odd d)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hqd : q ∣ 2 ^ (2 * d) + 1) :
    orderOf (-4 : ZMod q) = d ∧ orderOf (2 : ZMod q) = 4 * d := by
  let : Fact d.Prime := ⟨hd⟩
  let : Fact q.Prime := ⟨hq⟩
  have hne : (-4 : ZMod q) ≠ 1 := by
    intro h
    have hz : ((5 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -h
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff 5 q).mp hz))
  have hn := orderOf_eq_prime ((twice_dvd_iff hdo).mp hqd) hne
  have hminus : orderOf (-1 : ZMod q) = 2 := by
    rw [orderOf_neg_one, ringChar.eq (ZMod q) q, if_neg hq2]
  have hcop : (orderOf (-1 : ZMod q)).Coprime (orderOf (-4 : ZMod q)) := by
    rw [hminus, hn]
    exact hdo.coprime_two_left
  have hfour : orderOf (4 : ZMod q) = 2 * d := by
    have hh := (Commute.all (-1 : ZMod q) (-4 : ZMod q)).orderOf_mul_eq_mul_orderOf_of_coprime hcop
    simpa only [neg_mul_neg, one_mul, hminus, hn] using hh
  have hsq : (2 : ZMod q) ^ 2 = 4 := by ring
  have hdv : 2 * d ∣ orderOf (2 : ZMod q) := by
    simpa only [hsq, hfour] using (orderOf_pow_dvd (x := (2 : ZMod q)) 2)
  have heven : 2 ∣ orderOf (2 : ZMod q) := (dvd_mul_right 2 d).trans hdv
  have heq := orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) heven
  rw [hsq, hfour] at heq
  exact ⟨hn, by omega⟩


/-- A lower bound on each of the two primes gives an upper bound on the product. -/
private theorem pair_box {p q x y : ℕ} (hne : p ≠ q) (xp : x ≤ p) (yq : y ≤ q)
    (hx : 128 ≤ x) (hy : 128 ≤ y)
    (bound : (((x:ℚ)+1)/((x:ℚ)-4)) * (((y:ℚ)+1)/((y:ℚ)-4)) ≤ 2101/2097) :
    (∀ z ∈ ({p,q} : Finset ℕ), 128 ≤ z ∧ ({p,q} : Finset ℕ).card + 3 ≤ z) ∧
    ∏ z ∈ ({p,q} : Finset ℕ), (((z:ℚ)+1)/((z:ℚ)-2-(({p,q} : Finset ℕ).card:ℚ))) ≤ 2101/2097 := by
  rw [Finset.card_pair hne]
  constructor
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  · have ratio {a b : ℕ} (ha : 128 ≤ a) (ab : a ≤ b) :
        ((b:ℚ)+1)/((b:ℚ)-4) ≤ ((a:ℚ)+1)/((a:ℚ)-4) := by
      have h1 : (128:ℚ) ≤ a := by exact_mod_cast ha
      have h2 : (a:ℚ) ≤ b := by exact_mod_cast ab
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have px : (128:ℚ) ≤ p := by exact_mod_cast hx.trans xp
    have qy : (128:ℚ) ≤ q := by exact_mod_cast hy.trans yq
    have xx : (128:ℚ) ≤ x := by exact_mod_cast hx
    rw [Finset.prod_pair hne]
    push_cast
    simp only [sub_sub]
    norm_num only [show (2:ℚ)+2=4 by norm_num]
    exact (mul_le_mul (ratio hx xp) (ratio hy yq)
      (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))).trans bound

/- Enumerate the possible indices using multiples of 4d, so every candidate
prime in the smaller box is tested only in its possible order classes. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem small_indices {d p q : ℕ} (hd : d.Prime) (h5 : d ≠ 5)
    (cl : d%8=5 ∨ d%8=7) (lt : p < q)
    (P : p.Prime ∧ p%3=2 ∧ 4*d ∣ p-1 ∧ p ∣ 4^d+1)
    (Q : q.Prime ∧ q%3=2 ∧ 4*d ∣ q-1 ∧ q ∣ 4^d+1)
    (small : p ≤ 5251) (box : p ≤ 2800 ∨ q ≤ 50000) :
    d ∈ [7,13,23,37,61,71,79,101,127,199,269,277,373,487] := by
  let roots := fun (t b : ℕ) => (Finset.range (b/(4*t)+1)).filter fun k =>
    let r := 4*t*k+1
    r%3=2 ∧ (4^t+1)%r=0
  let viable := fun t : ℕ => decide ((t%8=5 ∨ t%8=7) ∧ t ≠ 5 ∧
    (roots t 5250).Nonempty ∧ ((roots t 2799).Nonempty ∨ 2 ≤ (roots t 49999).card) ∧ t.Prime)
  have table : (List.range 1313).filter viable =
      [7,13,23,37,61,71,79,101,127,199,269,277,373,487] := by decide +kernel
  obtain ⟨hp,hp3,⟨u,hu⟩,hpd⟩ := P
  obtain ⟨hq,hq3,⟨v,hv⟩,hqd⟩ := Q
  have p0 := hp.pos
  have q0 := hq.pos
  have dp := hd.pos
  have kpos : 0 < 4*d := by omega
  have member {k b r : ℕ} (h : r=4*d*k+1) (h3 : r%3=2)
      (div : r ∣ 4^d+1) (cap : r ≤ b+1) : k ∈ roots d b := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_,?_⟩
    · apply Nat.lt_succ_of_le
      exact (Nat.le_div_iff_mul_le kpos).mpr (by rw [Nat.mul_comm k]; omega)
    · simpa only [← h] using And.intro h3 (Nat.mod_eq_zero_of_dvd div)
  have up : p=4*d*u+1 := by omega
  have vq : q=4*d*v+1 := by omega
  have du : 4*d ≤ p-1 := Nat.le_of_dvd (by have := hp.two_le; omega) ⟨u,hu⟩
  have first := member up hp3 hpd (show p ≤ 5250+1 from small)
  have last : (roots d 2799).Nonempty ∨ 2 ≤ (roots d 49999).card := by
    rcases box with h | h
    · exact Or.inl ⟨u,member up hp3 hpd h⟩
    · have us := member up hp3 hpd (show p ≤ 49999+1 by omega)
      have vs := member vq hq3 hqd (show q ≤ 49999+1 by omega)
      have uv : u ≠ v := by rintro rfl; omega
      exact Or.inr ((Finset.one_lt_card).mpr ⟨u,us,v,vs,uv⟩)
  rw [← table]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    decide_eq_true ⟨cl,h5,⟨u,first⟩,last,hd⟩⟩

/- The binary modular exponentiation and Lucas certificate follow @Pixelstorm44. -/
private def residue (a M : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e%M
  | fuel+1, e =>
    if e=0 then 1%M else
      let v := residue a M fuel (e/2)
      (v*v*a^(e%2))%M

private theorem residue_spec (a M fuel e : ℕ) : residue a M fuel e = a^e%M := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    rw [residue]
    split
    next he => simp [he]
    next he =>
      rw [ih]
      have eqn : a^e=(a^(e/2)*a^(e/2))*a^(e%2) := by
        rw [← pow_add,← pow_add]
        congr 1
        omega
      rw [eqn]
      exact ((Nat.mod_modEq _ M).mul (Nat.mod_modEq _ M)).mul_right _


private theorem primeCert (p g : ℕ) (L : List (ℕ × ℕ))
    (hp : ∀ a ∈ L, Nat.Prime a.1) (hl : p-1 = (L.map (fun a => a.1^a.2)).prod)
    (h1 : residue g p 512 (p-1)=1)
    (ht : L.all (fun a => decide (residue g p 512 ((p-1)/a.1) ≠ 1%p)) = true) :
    Nat.Prime p := by
  refine lucas_primality p (g : ZMod p) ?_ (fun q hq hd => ?_)
  · rw [residue_spec] at h1
    have H := congrArg (fun t : ℕ => (t : ZMod p)) h1
    simpa only [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_one] using H
  · rw [hl] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have eqn : q = a.1 := (Nat.prime_dvd_prime_iff_eq hq (hp a ha)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    have ht' := List.all_eq_true.mp ht a ha
    simp only [decide_eq_true_eq,residue_spec] at ht'
    intro he
    apply ht'
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simpa using he



private theorem prime_184481113 : Nat.Prime 184481113 := by
  apply primeCert 184481113 15 [(2, 3), (3, 1), (37, 1), (83, 1), (2503, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_148587949 : Nat.Prime 148587949 := by
  apply primeCert 148587949 6 [(2, 2), (3, 2), (61, 1), (71, 1), (953, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_36558773 : Nat.Prime 36558773 := by
  apply primeCert 36558773 2 [(2, 2), (17, 1), (43, 1), (12503, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_916978591 : Nat.Prime 916978591 := by
  apply primeCert 916978591 11 [(2, 1), (3, 3), (5, 1), (11, 1), (59, 1), (5233, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_381364611866507317969 : Nat.Prime 381364611866507317969 := by
  apply primeCert 381364611866507317969 11 [(2, 4), (3, 2), (79, 1), (36558773, 1), (916978591, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_36558773
  · exact prime_916978591

private theorem prime_1067851 : Nat.Prime 1067851 := by
  apply primeCert 1067851 3 [(2, 1), (3, 3), (5, 2), (7, 1), (113, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_23492723 : Nat.Prime 23492723 := by
  apply primeCert 23492723 2 [(2, 1), (11, 1), (1067851, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1067851

private theorem prime_9491060093 : Nat.Prime 9491060093 := by
  apply primeCert 9491060093 3 [(2, 2), (101, 1), (23492723, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_23492723

private theorem prime_13235309 : Nat.Prime 13235309 := by
  apply primeCert 13235309 2 [(2, 2), (827, 1), (4001, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5218735279937 : Nat.Prime 5218735279937 := by
  apply primeCert 5218735279937 3 [(2, 6), (61, 1), (101, 1), (13235309, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_13235309

private theorem prime_534301 : Nat.Prime 534301 := by
  apply primeCert 534301 2 [(2, 2), (3, 1), (5, 2), (13, 1), (137, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_53430101 : Nat.Prime 53430101 := by
  apply primeCert 53430101 2 [(2, 2), (5, 2), (534301, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_534301

private theorem prime_1068602021 : Nat.Prime 1068602021 := by
  apply primeCert 1068602021 2 [(2, 2), (5, 1), (53430101, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_53430101

private theorem prime_76554648784441 : Nat.Prime 76554648784441 := by
  apply primeCert 76554648784441 23 [(2, 3), (3, 2), (5, 1), (199, 1), (1068602021, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1068602021

private theorem prime_38277324392221 : Nat.Prime 38277324392221 := by
  apply primeCert 38277324392221 6 [(2, 2), (3, 2), (5, 1), (199, 1), (1068602021, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1068602021

private theorem prime_3494467 : Nat.Prime 3494467 := by
  apply primeCert 3494467 2 [(2, 1), (3, 2), (83, 1), (2339, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6996402304983061 : Nat.Prime 6996402304983061 := by
  apply primeCert 6996402304983061 6 [(2, 2), (3, 1), (5, 1), (137, 1), (373, 1), (653, 1), (3494467, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3494467

private theorem sub_seed {m d : ℕ} (hm : Odd m) (div : d ∣ m) : 4^d+1 ∣ 2^(2*m)+1 := by
  obtain ⟨k,rfl⟩ := div
  have h := (Nat.odd_mul.mp hm).2.nat_add_dvd_pow_add_pow (4^d) 1
  simpa only [one_pow, ←pow_mul, pow_mul 2 2, show (2:ℕ)^2=4 by decide] using h

/-- The two roots lie in the repeated set and both have order exactly 4d. -/
private theorem repeated_pair {n m d : ℕ} {S : Finset ℕ} (hm : Odd m) (a : padicValNat 2 n=2*m)
    (div : d ∣ m) (hd : d.Prime) (h5 : d ≠ 5) (cl : d%8=5 ∨ d%8=7)
    (roots : ∀ c, c.Prime → c%3=2 → c ∣ 2^padicValNat 2 n+1 → c=5 ∨ c∈S) :
    ∃ p q : ℕ, p < q ∧
      (p ∈ S ∧ p.Prime ∧ p%3=2 ∧ 4*d ∣ p-1 ∧ p ∣ 4^d+1 ∧ orderOf (2:ZMod p)=4*d) ∧
      (q ∈ S ∧ q.Prime ∧ q%3=2 ∧ 4*d ∣ q-1 ∧ q ∣ 4^d+1 ∧ orderOf (2:ZMod q)=4*d) := by
  obtain ⟨p,q,ne,P,Q⟩ := two_factor_primes hd h5 cl
  have root (r : ℕ) (R : r.Prime ∧ r%3=2 ∧ r≠2 ∧ r≠5 ∧ r∣2^(2*d)+1) := by
    obtain ⟨hr,h3,h2,hn5,hdiv⟩ := R
    have localDiv : r ∣ 4^d+1 := by simpa only [pow_mul 2 2, show (2:ℕ)^2=4 by decide] using hdiv
    have ord := (exact_orders hd (Nat.odd_iff.mpr (by omega)) hr h2 hn5 hdiv).2
    letI : Fact r.Prime := ⟨hr⟩
    have nz : (2:ZMod r) ≠ 0 := by
      intro h
      have hdiv2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
      exact h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdiv2)
    have period := ZMod.orderOf_dvd_card_sub_one nz
    rw [ord] at period
    have mem := (roots r hr h3 (a ▸ localDiv.trans (sub_seed hm div))).resolve_left hn5
    exact And.intro mem (And.intro hr (And.intro h3 (And.intro period (And.intro localDiv ord))))
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨p,q,h,root p P,root q Q⟩
  · exact ⟨q,p,h,root q Q,root p P⟩

private theorem component_prime {n b r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (bmem : b ∈ n.primeFactors) (prime : r.Prime) (odd : r≠2)
    (dvd : r ∣ 1+b^n.factorization b) : r ∈ n.primeFactors := by
  have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn bmem dvd
  exact Nat.mem_primeFactors.mpr ⟨prime,((Nat.coprime_primes prime Nat.prime_two).mpr odd).dvd_of_dvd_mul_left h,hn.2.ne'⟩

private theorem binary_prime {n m d r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Odd m) (a : padicValNat 2 n=2*m) (dmem : d ∣ m) (prime : r.Prime) (r2 : r≠2)
    (dv : r ∣ 4^d+1) : r ∈ n.primeFactors := by
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  apply component_prime hn two prime r2
  rw [Nat.factorization_def n Nat.prime_two,a,add_comm]
  exact dv.trans (sub_seed hm dmem)

private theorem off_set {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (mem : r∈n.primeFactors)
    (r2 : r≠2) (out : r∉S) : n.factorization r=1 := by
  have prime := Nat.prime_of_mem_primeFactors mem
  have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
  have lt : ¬ 2 ≤ n.factorization r := fun h => out ((hS r).mpr
    ⟨prime,r2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  omega

private theorem exhausted {n m d : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Odd m) (a : padicValNat 2 n=2*m) (dm : d∣m)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (size : S.card=2)
    (allS : ∀ r ∈ S, r%3=2 ∧ r∣4^d+1)
    (uniq : ∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=1 → r=5)
    (no5 : ∀ r∈n.primeFactors, r≠2 → ¬5∣1+r^n.factorization r)
    (listed : d∈[7,13,23,37,61,71,79,101,127,199,269,277,373,487]) : d=7 := by
  have seed {r : ℕ} (pr : r.Prime) (odd : r ≠ 2) (dv : r∣4^d+1) : r∈n.primeFactors :=
    binary_prime hn hm a dm pr odd dv
  have simple {r : ℕ} (mem : r∈n.primeFactors) (h3 : r%3=1) : n.factorization r=1 :=
    off_set hn hS mem (by omega) (fun h => by have := (allS r h).1; omega)
  have step {p r : ℕ} (mem : p∈n.primeFactors) (one : p%3=1) (pr : r.Prime)
      (odd : r≠2) (h : r∣p+1) : r∈n.primeFactors := by
    apply component_prime hn mem pr odd
    simpa only [simple mem one,pow_one,add_comm] using h
  have stop5 {p : ℕ} (mem : p∈n.primeFactors) (one : p%3=1) (h : 5∣p+1) : False := by
    apply no5 p mem (by omega)
    simpa only [simple mem one,pow_one,add_comm] using h
  have repeated {r : ℕ} (mem : r∈n.primeFactors) (odd : r≠2) (nf : r≠5) (two : r%3=2) : r∈S := by
    by_contra out
    have e := off_set hn hS mem odd out
    exact nf (uniq r mem two (by rw [e]))
  have stop3 {p : ℕ} (mem : p∈n.primeFactors) (p2 : p≠2) (p5 : p≠5) (two : p%3=2)
      (h : ¬ p∣4^d+1) : False := h (allS p (repeated mem p2 p5 two)).2
  have fromSeed {r : ℕ} (pr : r.Prime) (odd : r≠2) (nf : r≠5) (two : r%3=2) (dv : r∣4^d+1) : r∈S :=
    repeated (seed pr odd dv) odd nf two
  have three {x y z : ℕ} (X : x∈S) (Y : y∈S) (Z : z∈S) (xy : x≠y) (xz : x≠z) (yz : y≠z) : False := by
    have sub : ({x,y}:Finset ℕ) ⊆ S := by
      intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact X
      · exact Y
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [size,Finset.card_pair xy])
    rw [←eq,Finset.mem_insert,Finset.mem_singleton] at Z
    exact Z.elim xz.symm yz.symm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl

  · exfalso
    have r157 := seed (by norm_num : Nat.Prime 157) (by decide) (by decide +kernel)
    have r79 := step r157 (by decide) (by norm_num : Nat.Prime 79) (by decide) (by decide +kernel)
    exact stop5 r79 (by decide) (by decide)
  · exfalso
    have r277 := seed (by norm_num : Nat.Prime 277) (by decide) (by decide +kernel)
    have r139 := step r277 (by decide) (by norm_num : Nat.Prime 139) (by decide) (by decide +kernel)
    exact stop5 r139 (by decide) (by decide)
  · exfalso
    have r184481113 := seed prime_184481113 (by decide) (by decide +kernel)
    have r23 := step r184481113 (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide +kernel)
    exact stop3 r23 (by decide) (by decide) (by decide) (by decide +kernel)
  · exfalso
    have r733 := seed (by norm_num : Nat.Prime 733) (by decide) (by decide +kernel)
    have r367 := step r733 (by decide) (by norm_num : Nat.Prime 367) (by decide) (by decide +kernel)
    have r23 := step r367 (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide +kernel)
    exact stop3 r23 (by decide) (by decide) (by decide) (by decide +kernel)
  · exfalso
    have r148587949 := seed prime_148587949 (by decide) (by decide +kernel)
    exact stop5 r148587949 (by decide) (by decide)
  · exfalso
    have r381364611866507317969 := seed prime_381364611866507317969 (by decide) (by decide +kernel)
    exact stop5 r381364611866507317969 (by decide) (by decide)
  · exfalso
    have r809 := fromSeed (by norm_num : Nat.Prime 809) (by decide) (by decide) (by decide) (by decide +kernel)
    have r9491060093 := fromSeed prime_9491060093 (by decide) (by decide) (by decide) (by decide +kernel)
    have r5218735279937 := fromSeed prime_5218735279937 (by decide) (by decide) (by decide) (by decide +kernel)
    exact three r809 r9491060093 r5218735279937 (by decide) (by decide) (by decide)
  · exfalso
    have r509 := fromSeed (by norm_num : Nat.Prime 509) (by decide) (by decide) (by decide) (by decide +kernel)
    have r18797 := fromSeed (by norm_num : Nat.Prime 18797) (by decide) (by decide) (by decide) (by decide +kernel)
    have r26417 := fromSeed (by norm_num : Nat.Prime 26417) (by decide) (by decide) (by decide) (by decide +kernel)
    exact three r509 r18797 r26417 (by decide) (by decide) (by decide)
  · exfalso
    have r76554648784441 := seed prime_76554648784441 (by decide) (by decide +kernel)
    have r38277324392221 := step r76554648784441 (by decide) prime_38277324392221 (by decide) (by decide +kernel)
    have r23 := step r38277324392221 (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide +kernel)
    exact stop3 r23 (by decide) (by decide) (by decide) (by decide +kernel)
  · exfalso
    have r3229 := seed (by norm_num : Nat.Prime 3229) (by decide) (by decide +kernel)
    exact stop5 r3229 (by decide) (by decide)
  · exfalso
    have r232681 := seed (by norm_num : Nat.Prime 232681) (by decide) (by decide +kernel)
    have r116341 := step r232681 (by decide) (by norm_num : Nat.Prime 116341) (by decide) (by decide +kernel)
    have r58171 := step r116341 (by decide) (by norm_num : Nat.Prime 58171) (by decide) (by decide +kernel)
    have r14543 := step r58171 (by decide) (by norm_num : Nat.Prime 14543) (by decide) (by decide +kernel)
    exact stop3 r14543 (by decide) (by decide) (by decide) (by decide +kernel)
  · exfalso
    have r6996402304983061 := seed prime_6996402304983061 (by decide) (by decide +kernel)
    have r4159 := step r6996402304983061 (by decide) (by norm_num : Nat.Prime 4159) (by decide) (by decide +kernel)
    exact stop5 r4159 (by decide) (by decide)
  · exfalso
    have r1949 := fromSeed (by norm_num : Nat.Prime 1949) (by decide) (by decide) (by decide) (by decide +kernel)
    have r7793 := fromSeed (by norm_num : Nat.Prime 7793) (by decide) (by decide) (by decide) (by decide +kernel)
    have r890237 := fromSeed (by norm_num : Nat.Prime 890237) (by decide) (by decide) (by decide) (by decide +kernel)
    exact three r1949 r7793 r890237 (by decide) (by decide) (by decide)

private theorem pair_eq {p q : ℕ} {S : Finset ℕ} (pS : p∈S) (qS : q∈S) (ne : p≠q)
    (size : S.card=2) : S={p,q} := by
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [size,Finset.card_pair ne])
  intro r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact pS
  · exact qS

private theorem exceptional_index {n m d : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Odd m) (a : padicValNat 2 n=2*m) (dm : d∣m) (hd : d.Prime) (h5 : d≠5)
    (cl : d%8=5 ∨ d%8=7) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (size : S.card=2)
    (outside : ¬ ((∀ z∈S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097))
    (roots : ∀ c, c.Prime → c%3=2 → c ∣ 2^padicValNat 2 n+1 → c=5 ∨ c∈S)
    (uniq : ∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=1 → r=5)
    (no5 : ∀ r∈n.primeFactors, r≠2 → ¬5∣1+r^n.factorization r) : d=7 := by
  obtain ⟨p,q,pq,⟨pS,pp,p3,pper,pdv,_⟩,⟨qS,qp,q3,qper,qdv,_⟩⟩ := repeated_pair hm a dm hd h5 cl roots
  have eq := pair_eq pS qS pq.ne size
  have out := eq ▸ outside
  have small : p ≤ 5251 := by
    by_contra! hi
    exact out (pair_box pq.ne (x:=5252) (y:=5252) (by omega) (by omega) (by decide) (by decide) (by norm_num))
  have box : p ≤ 2800 ∨ q ≤ 50000 := by
    by_contra! hi
    exact out (pair_box pq.ne (x:=2801) (y:=50001) (by omega) (by omega) (by decide) (by decide) (by norm_num))
  have listed := small_indices hd h5 cl pq ⟨pp,p3,pper,pdv⟩ ⟨qp,q3,qper,qdv⟩ small box
  apply exhausted hn hm a dm hS size _ uniq no5 listed
  intro r hr
  rw [eq, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact ⟨p3,pdv⟩
  · exact ⟨q3,qdv⟩

private theorem pow_period (b e t M : ℕ) (large : 1<M) (one : b^t%M=1) :
    b^e%M=b^(e%t)%M := by
  conv_lhs => rw [← Nat.mod_add_div e t,pow_add,pow_mul]
  rw [Nat.mul_mod,Nat.pow_mod (b^t) (e/t) M,one,one_pow,
    Nat.one_mod_eq_one.mpr (by omega),Nat.mul_one,Nat.mod_mod]

/-- With the repeated set fixed, neither repeated prime can divide the half exponent.
Thus the seed does not supply a square of 29. The multiple-of-four exponent at 113
prevents 113 from supplying 29, leaving a simple prime above 29. -/
private theorem fixed_suppliers {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hm : Odd m)
    (a : padicValNat 2 n=2*m) (hS : ∀ p, p∈({29,113}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (h13 : n.factorization 13≠1) (dm : 7∣m)
    (roots : ∀ c, c.Prime → c%3=2 → c ∣ 2^padicValNat 2 n+1 → c=5 ∨ c∈({29,113}:Finset ℕ))
    (uniq : ∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=1 → r=5)
    (no5 : ∀ r∈n.primeFactors, r≠2 → ¬5∣1+r^n.factorization r)
    (extra : ∀ z∈({29,113}:Finset ℕ), z^2∣2^padicValNat 2 n+1 ∨
      ∃ p∈n.primeFactors, p≠2 ∧ p≠z ∧ z∣1+p^n.factorization p)
    (classes : ∀ l∈m.primeFactors, l=7 ∨ l%8=1 ∨ l%8=3) :
    ¬3∣m ∧ ¬49∣m ∧ ¬113∣m ∧ 4∣n.factorization 113 ∧
    ∃ p∈n.primeFactors, n.factorization p=1 ∧ 463≤p ∧ 29∣p+1 := by
  have no3 : ¬3∣m := by
    intro h
    have mem := binary_prime hn hm a h (by decide : Nat.Prime 13) (by decide) (by decide)
    exact h13 (off_set hn hS mem (by decide) (by decide))
  have no49 : ¬49∣m := by
    intro h
    have div := (show 197∣4^49+1 by decide).trans (sub_seed hm h)
    have := roots 197 (by norm_num) (by decide) (a ▸ div)
    norm_num at this
  have no113 : ¬113∣m := by
    intro h
    have mem := binary_prime hn hm a h (by norm_num : Nat.Prime 58309) (by decide) (by decide +kernel)
    have val := off_set hn hS mem (by decide) (by decide)
    have h5 := no5 58309 mem (by decide)
    rw [val] at h5
    exact h5 (by decide)
  have m113 := binary_prime hn hm a dm (by norm_num : Nat.Prime 113) (by decide) (by decide)
  have ev : n.factorization 113%2=0 := by
    by_contra h
    have := uniq 113 m113 (by decide) (by omega)
    omega
  have four : 4∣n.factorization 113 := by
    by_contra h
    have rem : n.factorization 113%4=2 := by omega
    have bad := no5 113 m113 (by decide)
    apply bad
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,pow_period 113 _ 4 5 (by decide) (by decide),rem]
    decide
  have no29 : ¬29∣m := by
    intro h
    have := classes 29 (Nat.mem_primeFactors.mpr ⟨by norm_num,h,hm.pos.ne'⟩)
    norm_num at this
  have single : ¬29^2 ∣ 2^padicValNat 2 n+1 := by
    intro h
    rw [a, pow_mul 2 2, show (2:ℕ)^2=4 by decide] at h
    have zero := Nat.mod_eq_zero_of_dvd h
    change (4^m+1)%841=0 at zero
    rw [Nat.add_mod, pow_period 4 _ 406 841 (by decide) (by decide +kernel)] at zero
    have tab : ∀ i : Fin 406, ((4^(i:ℕ))%841+1%841)%841=0 → 29∣(i:ℕ) := by decide +kernel
    have used := tab ⟨m%406,Nat.mod_lt _ (by decide)⟩ zero
    change 29∣m%406 at used
    omega
  obtain ⟨p,pm,p2,p29,pdvd⟩ := (extra 29 (by decide)).resolve_left single
  have p113 : p≠113 := by
    rintro rfl
    have zero := Nat.mod_eq_zero_of_dvd pdvd
    rw [Nat.add_mod,pow_period 113 _ 28 29 (by decide) (by decide)] at zero
    have tab : ∀ i : Fin 28, 4∣(i:ℕ) → (1%29+113^(i:ℕ)%29)%29≠0 := by decide +kernel
    exact tab ⟨n.factorization 113%28,Nat.mod_lt _ (by decide)⟩ (by change 4∣n.factorization 113%28; omega) zero
  have out : p∉({29,113}:Finset ℕ) := by simp [p29,p113]
  have val := off_set hn hS pm p2 out
  rw [val,pow_one,add_comm] at pdvd
  have hp := Nat.prime_of_mem_primeFactors pm
  have p3 : p%3≠2 := by
    intro h
    have eq := uniq p pm h (by rw [val])
    subst p
    norm_num at pdvd
  have big : 463≤p := by
    by_contra! small
    have tab : ∀ i : Fin 463, 29∣(i:ℕ)+1 → (i:ℕ)%3≠2 → ¬Nat.Prime (i:ℕ) := by decide +kernel
    exact tab ⟨p,small⟩ pdvd p3 hp
  exact ⟨no3,no49,no113,four,p,pm,val,big,pdvd⟩

/-- With exactly two repeated odd primes, bound the case in which all prime divisors
of the half exponent are one or three modulo eight. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ m : ℕ, Odd m → padicValNat 2 n=2*m → ∀ S : Finset ℕ,
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → S.card=2 →
    ¬ ((∀ z∈S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
    n.factorization 13≠1 → n.factorization 3=1 → n.factorization 5=1 →
    n.primeFactors.card%2=1 → ¬5∣m → (∀ l∈m.primeFactors, l%8=1 ∨ l%8=3) →
    (∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=1 → r=5) →
    (∀ c, c.Prime → c%3=2 → c∣2^(2*m)+1 → c=5 ∨ c∈S) →
    (∀ r∈n.primeFactors, r≠2 → ¬5∣1+r^n.factorization r) →
    (∀ z∈S, z^2∣2^(2*m)+1 ∨ ∃ p∈n.primeFactors, p≠2 ∧ p≠z ∧ z∣1+p^n.factorization p) →
    padicValNat 2 n ≤ A

/-- The exceptional prime index is seven. Bound this fixed repeated set with a
simple prime supplying 29 and the stated restrictions on the half exponent. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ m : ℕ, Odd m → padicValNat 2 n=2*m →
    (∀ p, p∈({29,113}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    n.factorization 13≠1 → n.factorization 3=1 → n.factorization 5=1 → n.primeFactors.card%2=1 →
    7∣m → ¬3∣m → ¬5∣m → ¬49∣m → ¬113∣m →
    (∀ l∈m.primeFactors, l=7 ∨ l%8=1 ∨ l%8=3) →
    4∣n.factorization 113 → (∃ p∈n.primeFactors, n.factorization p=1 ∧ 463≤p ∧ 29∣p+1) →
    (∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=1 → r=5) →
    (∀ c, c.Prime → c%3=2 → c∣2^(2*m)+1 → c=5 ∨ c∈({29,113}:Finset ℕ)) →
    (∀ r∈n.primeFactors, r≠2 → ¬5∣1+r^n.factorization r) →
    (∀ z∈({29,113}:Finset ℕ), z^2∣2^(2*m)+1 ∨
      ∃ p∈n.primeFactors, p≠2 ∧ p≠z ∧ z∣1+p^n.factorization p) → padicValNat 2 n ≤ A

/-- For three or more repeated primes, bound the half exponents subject to the
pair of repeated binary roots of exact order 4d for each indicated prime d. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ m : ℕ, Odd m → padicValNat 2 n=2*m → ∀ S : Finset ℕ,
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 3≤S.card →
    ¬ ((∀ z∈S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
    n.factorization 13≠1 → n.factorization 3=1 → n.factorization 5=1 →
    n.primeFactors.card%2=1 → ¬5∣m →
    (∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=1 → r=5) →
    (∀ c, c.Prime → c%3=2 → c∣2^(2*m)+1 → c=5 ∨ c∈S) →
    (∀ r∈n.primeFactors, r≠2 → ¬5∣1+r^n.factorization r) →
    (∀ z∈S, z^2∣2^(2*m)+1 ∨ ∃ p∈n.primeFactors, p≠2 ∧ p≠z ∧ z∣1+p^n.factorization p) →
    (∀ d∈m.primeFactors, (d%8=5 ∨ d%8=7) → ∃ p q : ℕ, p<q ∧ p∈S ∧ q∈S ∧
      p%3=2 ∧ q%3=2 ∧ p∣4^d+1 ∧ q∣4^d+1 ∧
      orderOf (2:ZMod p)=4*d ∧ orderOf (2:ZMod q)=4*d) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1_H1_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max (max A B) C, ?_⟩
  intro n hn S hS size outside h13 h3 even witness extra
  obtain ⟨q,small,_,_,_,val,uniq,_,roots,_,_,card,res,_,noDiv,order,no5⟩ := witness
  obtain rfl : q=5 := by omega
  let m := padicValNat 2 n/2
  have a : padicValNat 2 n=2*m := by dsimp [m]; omega
  have mOdd : Odd m := by
    apply Nat.odd_iff.mpr
    by_contra h
    have bad := order 2 (by dsimp [m] at h; omega)
    norm_num at bad
  have m5 : ¬5∣m := fun h => noDiv (a ▸ dvd_mul_of_dvd_right h 2)
  have cc : n.primeFactors.card%2=1 := by
    have ne : n.primeFactors.card%2≠0 := fun h => by have bad := card.mp h; rw [val] at bad; norm_num at bad
    omega
  have hroot := roots
  have hextra := extra
  rw [a] at hroot hextra
  by_cases two : S.card=2
  · have classes : ∀ d∈m.primeFactors, d=7 ∨ d%8=1 ∨ d%8=3 := by
      intro d mem
      have prime := Nat.prime_of_mem_primeFactors mem
      have dvd := Nat.dvd_of_mem_primeFactors mem
      have nd : d≠5 := fun e => m5 (e ▸ dvd)
      have odd := Nat.odd_iff.mp (mOdd.of_dvd_nat dvd)
      by_cases cl : d%8=5 ∨ d%8=7
      · exact Or.inl (exceptional_index hn mOdd a dvd prime nd cl hS two outside roots uniq no5)
      · omega
    by_cases seven : 7∣m
    · have atroot (p : ℕ) (hp : p.Prime) (h35 : p%3=2) (nf : p≠5) (div : p∣4^7+1) : p∈S :=
        (roots p hp h35 (a ▸ div.trans (sub_seed mOdd seven))).resolve_left nf
      obtain rfl : S=({29,113}:Finset ℕ) := pair_eq (atroot 29 (by norm_num) (by decide) (by decide) (by decide))
        (atroot 113 (by norm_num) (by decide) (by decide) (by decide)) (by decide) two
      obtain ⟨n3,n49,n113,four,supp⟩ := fixed_suppliers hn mOdd a hS h13 seven roots uniq no5 extra classes
      exact (hB n hn m mOdd a hS h13 h3 val cc seven n3 m5 n49 n113 classes four supp
        uniq hroot no5 hextra).trans ((le_max_right A B).trans (le_max_left _ _))
    · have good : ∀ d∈m.primeFactors, d%8=1 ∨ d%8=3 := by
        intro d mem
        exact (classes d mem).resolve_left (fun e => seven (e ▸ Nat.dvd_of_mem_primeFactors mem))
      exact (hA n hn m mOdd a S hS two outside h13 h3 val cc m5 good uniq hroot no5 hextra).trans
        ((le_max_left A B).trans (le_max_left _ _))
  · apply le_trans _ (le_max_right (max A B) C)
    apply hC n hn m mOdd a S hS (by omega) outside h13 h3 val cc m5 uniq hroot no5 hextra
    intro d mem cl
    have dvd := Nat.dvd_of_mem_primeFactors mem
    obtain ⟨p,q,lt,⟨pm,_,p3,_,pd,po⟩,⟨qm,_,q3,_,qd,qo⟩⟩ := repeated_pair mOdd a dvd
      (Nat.prime_of_mem_primeFactors mem) (fun e => m5 (e ▸ dvd)) cl roots
    exact ⟨p,q,lt,pm,qm,p3,q3,pd,qd,po,qo⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1_H1_R2_H2_R1
