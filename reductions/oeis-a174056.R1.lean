import OMAStatements.S_oeis_a174056

/-! Prime sums of three Mersenne primes must use 3. Reduction modulo 7 gives
a further restriction on the exponents in each of the two remaining cases.
The eight proposed members are certified separately. -/
namespace OMA.R_oeis_a174056_R1

private def residue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, n => let r := residue m a f (n/2); (r*r*a^(n%2)) % m

private theorem residue_spec (m a f n : ℕ) (h : n < 2^f) :
    (residue m a f n : ZMod m) = (a : ZMod m)^n := by
  induction f generalizing n with
  | zero =>
    have hn : n=0 := by simpa using h
    subst n
    simp [residue]
  | succ f ih =>
    have hn : n/2 < 2^f := by rw [pow_succ] at h; omega
    simp only [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hn]
    rw [← pow_add, ← pow_add]
    congr 1
    omega

private theorem primeSumLarge : Nat.Prime 162259895799233006081715459850241 := by
  have calcPow (n : ℕ) (hn : n < 2^108) : (3 : ZMod 162259895799233006081715459850241)^n = (residue 162259895799233006081715459850241 3 108 n : ZMod 162259895799233006081715459850241) :=
    (residue_spec 162259895799233006081715459850241 3 108 n hn).symm
  apply lucas_primality _ 3
  · rw [calcPow _ (by decide)]
    decide +kernel
  · intro q hq hd
    rw [show 162259895799233006081715459850241-1 = 2^89*5*13*37*109 by decide] at hd
    have hh : q ∣ 2^89 ↔ q=2 := ⟨fun h => (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h),
      fun h => h ▸ dvd_pow_self _ (by decide)⟩
    simp only [hq.dvd_mul, hh, Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 37), Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 109)] at hd
    rcases hd with ((((rfl|rfl)|rfl)|rfl)|rfl) <;> rw [calcPow _ (by decide)] <;> decide +kernel

private theorem primeSumSmall : Nat.Prime 2147483777 := by
  have calcPow (n : ℕ) (hn : n < 2^32) : (3 : ZMod 2147483777)^n = (residue 2147483777 3 32 n : ZMod 2147483777) :=
    (residue_spec 2147483777 3 32 n hn).symm
  apply lucas_primality _ 3
  · rw [calcPow _ (by decide)]
    decide +kernel
  · intro q hq hd
    rw [show 2147483777-1 = 2^7*97*257*673 by decide] at hd
    have hh : q ∣ 2^7 ↔ q=2 := ⟨fun h => (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h),
      fun h => h ▸ dvd_pow_self _ (by decide)⟩
    simp only [hq.dvd_mul, hh, Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 97), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 257), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 673)] at hd
    rcases hd with (((rfl|rfl)|rfl)|rfl) <;> rw [calcPow _ (by decide)] <;> decide +kernel

private theorem knownMersenne (e : ℕ) (h : e=2 ∨ e=3 ∨ e=5 ∨ e=7 ∨ e=31 ∨ e=89 ∨ e=107) :
    (mersenne e).Prime := by
  rcases h with h|h|h|h|h|h|h <;> subst e
  · decide
  all_goals
    apply lucas_lehmer_sufficiency _ (by decide)
    apply (LucasLehmer.residue_eq_zero_iff_sMod_eq_zero _ (by decide)).mpr
    decide +kernel

private theorem listed {p : ℕ}
    (hp : p ∈ ({13,17,37,41,137,257,2147483777,162259895799233006081715459850241} : Set ℕ)) :
    p.Prime ∧ ∃ i j k : ℕ, (mersenne i).Prime ∧ (mersenne j).Prime ∧ (mersenne k).Prime ∧
      p=mersenne i+mersenne j+mersenne k := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals constructor
  any_goals exact primeSumLarge
  any_goals exact primeSumSmall
  any_goals norm_num1
  all_goals first
    | exact ⟨2,2,3,knownMersenne _ (by decide),knownMersenne _ (by decide),knownMersenne _ (by decide),by decide⟩
    | exact ⟨2,3,3,knownMersenne _ (by decide),knownMersenne _ (by decide),knownMersenne _ (by decide),by decide⟩
    | exact ⟨2,2,5,knownMersenne _ (by decide),knownMersenne _ (by decide),knownMersenne _ (by decide),by decide⟩
    | exact ⟨2,3,5,knownMersenne _ (by decide),knownMersenne _ (by decide),knownMersenne _ (by decide),by decide⟩
    | exact ⟨2,3,7,knownMersenne _ (by decide),knownMersenne _ (by decide),knownMersenne _ (by decide),by decide⟩
    | exact ⟨2,7,7,knownMersenne _ (by decide),knownMersenne _ (by decide),knownMersenne _ (by decide),by decide⟩
    | exact ⟨2,7,31,knownMersenne _ (by decide),knownMersenne _ (by decide),knownMersenne _ (by decide),by decide⟩
    | exact ⟨2,89,107,knownMersenne _ (by decide),knownMersenne _ (by decide),knownMersenne _ (by decide),by decide⟩

private theorem powModSeven (e : ℕ) : 2^e % 7 = 2^(e%3) % 7 := by
  conv_lhs => rw [show e=3*(e/3)+e%3 by omega, pow_add, pow_mul]
  simp [Nat.mul_mod, Nat.pow_mod]

private theorem mersenneModThree {e : ℕ} (hp : (mersenne e).Prime) (h : e≠2) :
    mersenne e % 3 = 1 := by
  obtain ⟨k,hk⟩ := hp.of_mersenne.odd_of_ne_two h
  have hm : 2^e % 3 = 2 := by
    rw [hk, pow_succ, pow_mul]
    simp [Nat.mul_mod,Nat.pow_mod]
  have := succ_mersenne e
  omega

/-- Two summands are 3. Modulo 7 only exponent 3 or exponents 5 modulo 6 remain. -/
def H1 : Prop := ∀ e : ℕ, (mersenne e).Prime → (e=3 ∨ e%6=5) →
    (2^e+5).Prime → 2^e+5 ∈ ({13,37} : Set ℕ)

/-- Exactly one summand is 3. Away from exponent 3, the two other exponents
must have the same nonzero residue modulo 3. -/
def H2 : Prop := ∀ i j : ℕ, 2 < i → 2 < j → (mersenne i).Prime → (mersenne j).Prime →
    (i=3 ∨ j=3 ∨ i%3=j%3) → (2^i+2^j+1).Prime →
    2^i+2^j+1 ∈ ({17,41,137,257,2147483777,162259895799233006081715459850241} : Set ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174056.main := by
  intro h1 h2
  ext p
  constructor
  · rintro ⟨hp,i,j,k,hi,hj,hk,he⟩
    have exclude (x : ℕ) (hx : x.Prime) (t : ℕ) (ht : t.Prime) (hlt : t<x) : x%t≠0 := by
      intro h
      rcases (Nat.dvd_prime hx).mp (Nat.dvd_of_mod_eq_zero h) with h|h <;> have := ht.two_le <;> omega
    have div3 (a : ℕ) (h : a.Prime) (h3 : a≠3) : a%3≠0 :=
      fun hz => by rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hz) with he|he <;> omega
    have big {a : ℕ} (h : (mersenne a).Prime) (hne : a ≠ 2) : 3 ≤ a := by have := h.of_mersenne.two_le; omega
    have twoCase (e : ℕ) (h : (mersenne e).Prime) (hE : p=2^e+5) : p ∈
        ({13,17,37,41,137,257,2147483777,162259895799233006081715459850241} : Set ℕ) := by
      have he' : e≠2 := by
        rintro rfl
        rw [hE] at hp
        exact (by decide : ¬Nat.Prime 9) hp
      have odd := h.of_mersenne.odd_of_ne_two he'
      have cut : e=3 ∨ e%6=5 := by
        by_contra! hn
        have hdiv := div3 e h.of_mersenne hn.1
        have hr : e%3=1 := by rcases odd with ⟨z,hz⟩; omega
        have hpow := powModSeven e
        rw [hr] at hpow
        have hgt : 7 < p := by
          rw [hE]
          have hb : 8 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (big h he')
          omega
        have := exclude p hp 7 (by decide) hgt
        norm_num at hpow
        omega
      have hm := h1 e h cut (hE ▸ hp)
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm ⊢
      omega
    have oneCase (a b : ℕ) (ha : (mersenne a).Prime) (hb : (mersenne b).Prime)
        (hna : a≠2) (hnb : b≠2) (hE : p=2^a+2^b+1) : p ∈
        ({13,17,37,41,137,257,2147483777,162259895799233006081715459850241} : Set ℕ) := by
      have cut : a=3 ∨ b=3 ∨ a%3=b%3 := by
        by_contra! hn
        have hda := div3 a ha.of_mersenne hn.1
        have hdb := div3 b hb.of_mersenne hn.2.1
        have hpowA := powModSeven a
        have hpowB := powModSeven b
        have hgt : 7 < p := by
          rw [hE]
          exact lt_of_lt_of_le (show 7 < 2^a from lt_of_lt_of_le (by decide : 7<8) (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (big ha hna))) ((Nat.le_add_right (2^a) (2^b)).trans (Nat.le_add_right _ 1))
        have hnp := exclude p hp 7 (by decide) hgt
        rcases (show a%3=1 ∨ a%3=2 by omega) with h|h <;>
          have h' : b%3=3-a%3 := by omega
        all_goals rw [h] at hpowA h'; rw [h'] at hpowB; norm_num at hpowA hpowB; omega
      have hm := h2 a b (big ha hna) (big hb hnb) ha hb cut (hE ▸ hp)
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm ⊢
      omega
    have hi' := succ_mersenne i
    have hj' := succ_mersenne j
    have hk' := succ_mersenne k
    have hm : mersenne 2 = 3 := by decide
    by_cases ei : i=2 <;> by_cases ej : j=2 <;> by_cases ek : k=2
    all_goals try subst i
    all_goals try subst j
    all_goals try subst k
    all_goals try simp only [hm] at he
    all_goals first
      | exact twoCase _ hi (by omega)
      | exact twoCase _ hj (by omega)
      | exact twoCase _ hk (by omega)
      | exact oneCase _ _ hi hj ei ej (by omega)
      | exact oneCase _ _ hi hk ei ek (by omega)
      | exact oneCase _ _ hj hk ej ek (by omega)
      | have m1 := mersenneModThree hi ei
        have m2 := mersenneModThree hj ej
        have m3 := mersenneModThree hk ek
        have hg : 3<p := by have := hi.two_le; have := hj.two_le; have := hk.two_le; omega
        have := exclude p hp 3 (by decide) hg
        omega
  · exact listed

end OMA.R_oeis_a174056_R1
