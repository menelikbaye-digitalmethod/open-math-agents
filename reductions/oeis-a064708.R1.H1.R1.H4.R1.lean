import OMAReductions.R_oeis_a064708_R1_H1_R1

/-! Three normalized boundary cofactors become ordinary primes after excluding proper powers.
For H2 see Bugeaud–Mignotte, On integers with identical digits, Thm. 2, and
Chakraborty–Hoque–Sharma, arXiv:1812.11874, Thm. 2.1, Table 1.
H3 is the odd-exponent case of Virbalas, arXiv:2605.31114, Thm. 1.1.
The choice of cofactors and congruences uses @harvitronix's PR #115154. -/
namespace OMA.R_oeis_a064708_R1_H1_R1_H4_R1

/-- The two positive normalized cofactors cannot be squares. -/
def H1 : Prop := ∀ e x : ℕ, 2 ≤ e → 2 ≤ x → 3^e+1 ≠ 4*x^2 ∧ 2^e+1 ≠ 3*x^2

/-- Two specialized ternary perfect-power exclusions. For the positive sign it is enough
to handle odd powers; the other sign also permits an even power as an input. -/
def H2 : Prop := ∀ e q k : ℕ, 13 ≤ e → e % 12 = 1 → q.Prime → 2 ≤ k →
    3^e ≠ 2*q^k+1 ∧ (Odd k → 3^e+1 ≠ 4*q^k)

/-- Odd proper powers among the binary Jacobsthal cofactors. -/
def H3 : Prop := ∀ e q k : ℕ, 13 ≤ e → e % 12 = 1 → q.Prime → 3 ≤ k → Odd k →
    2^e+1 ≠ 3*q^k

/-- Once the normalized cofactors are primes, an offset other than their positions or
the central multiple of six must obstruct the run. -/
def H4 : Prop := ∀ e : ℕ, 13 ≤ e → e % 12 = 1 → e.Prime →
    ((((3^e-1)/2).Prime ∧ ((3^e+1)/4).Prime) →
      ∃ i ∈ ({0,1,2,4,6,8} : Finset ℕ), (2*3^e-5+i).primeFactors.card ≠ 2) ∧
    (((2^e+1)/3).Prime →
      ∃ i ∈ ({0,1,2,3,4,6,7} : Finset ℕ), (2^e*3-5+i).primeFactors.card ≠ 2)

lemma prime_of_stripped_window {t c : ℕ} (ht : 1 < t) (hc : 1 < c)
    (cop : t.Coprime c) (card : (t*c).primeFactors.card = 2)
    (excl : ∀ q k : ℕ, q.Prime → 2 ≤ k → t ≠ q^k) : t.Prime := by
  have ct := OMA.R_oeis_a064708_R1.pp_of_coprime_mul rfl cop ht hc card
  have pr := Nat.minFac_prime (show t ≠ 1 by omega)
  have eqn := OMA.R_oeis_a064708_R1.pow_of_card_one pr (Nat.minFac_dvd t) (by omega) ct
  generalize t.factorization t.minFac = k at eqn
  obtain _ | k := k
  · simp at eqn; omega
  obtain _ | k := k
  · simp only [Nat.zero_add,pow_one] at eqn
    exact eqn.symm ▸ pr
  · exact (excl _ _ pr (by omega) eqn).elim

theorem prime_exponent {s e : ℕ} (hs : 2 ≤ s) (he : 2 ≤ e) (oe : Odd e)
    (pr : ((s^e+1)/(s+1)).Prime) : e.Prime := by
  refine Nat.prime_iff_not_exists_mul_eq.mpr ⟨he,?_⟩
  rintro ⟨m,n,hm,hn,rfl⟩
  have m2 : 2 ≤ m := by by_contra! z; interval_cases m <;> simp_all
  have n2 : 2 ≤ n := by by_contra! z; interval_cases n <;> simp_all
  have om := (Nat.odd_mul.mp oe).1
  have on := (Nat.odd_mul.mp oe).2
  have eq (j : ℕ) (oj : Odd j) : (s+1)*((s^j+1)/(s+1))=s^j+1 :=
    Nat.mul_div_cancel' (by simpa using oj.nat_add_dvd_pow_add_pow s 1)
  have small := eq m om
  have big := eq (m*n) oe
  have md : s^m+1 ∣ s^(m*n)+1 := by
    rw [pow_mul]; simpa using on.nat_add_dvd_pow_add_pow (s^m) 1
  have div := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < s+1) (big ▸ small ▸ md)
  have sm : s < s^m := by
    simpa using Nat.pow_lt_pow_right (by omega : 1 < s) (by omega : 1 < m)
  have lm : m < m*n := by nlinarith [Nat.mul_le_mul_left m n2]
  have sb := Nat.pow_lt_pow_right (by omega : 1 < s) lm
  rcases (Nat.dvd_prime pr).mp div with low | high
  · rw [low,Nat.mul_one] at small; omega
  · rw [high] at small; omega

private lemma even_case {q k : ℕ} (pr : q.Prime) (hk : 2 ≤ k) (evenk : Even k) :
    ∃ x : ℕ, 2 ≤ x ∧ q^k=x^2 := by
  obtain ⟨l,rfl⟩ := evenk
  exact ⟨q^l,pr.two_le.trans (Nat.le_self_pow (by omega) _),by rw [pow_add,pow_two]⟩

private lemma ternary (sq : H1) (exclude : H2) {e : ℕ} (he : 13 ≤ e) (r : e % 12=1)
    (run : ∀ i < 9, (2*3^e-5+i).primeFactors.card=2) :
    ((3^e-1)/2).Prime ∧ ((3^e+1)/4).Prime := by
  have big : 27 ≤ 3^e := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3 ≤ e)
  have residue : 3^e % 8=3 := by
    rw [show e=2*(e/2)+1 by omega,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (3^2)]
    norm_num
  have cop (t : ℕ) (ht : t % 2=1) : t.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  constructor
  · let t := (3^e-1)/2
    have eq : 3^e=2*t+1 := by dsimp [t]; omega
    apply prime_of_stripped_window (c:=4) (by omega : 1 < t) (by decide)
      ((cop t (by omega)).pow_right 2)
    · simpa only [show 2*3^e-5+3=t*4 by omega] using run 3 (by decide)
    · intro q k pr hk same
      exact (exclude e q k he r pr hk).1 (same ▸ eq)
  · let t := (3^e+1)/4
    have eq : 3^e+1=4*t := by dsimp [t]; omega
    apply prime_of_stripped_window (c:=8) (by omega : 1 < t) (by decide)
      ((cop t (by omega)).pow_right 3)
    · simpa only [show 2*3^e-5+7=t*8 by omega] using run 7 (by decide)
    · intro q k pr hk same
      rw [same] at eq
      rcases Nat.even_or_odd k with ev | od
      · obtain ⟨x,hx,ex⟩ := even_case pr hk ev
        exact (sq e x (by omega) hx).1 (ex ▸ eq)
      · exact (exclude e q k he r pr hk).2 od eq

private lemma binary (sq : H1) (exclude : H3) {e : ℕ} (he : 13 ≤ e) (r : e % 12=1)
    (run : ∀ i < 9, (2^e*3-5+i).primeFactors.card=2) : ((2^e+1)/3).Prime := by
  have big : 16 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4 ≤ e)
  have residue : 2^e % 9=2 := by
    rw [show e=6*(e/6)+1 by omega,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^6)]
    norm_num
  let t := (2^e+1)/3
  have eq : 2^e+1=3*t := by dsimp [t]; omega
  have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ t by omega)).symm
  apply prime_of_stripped_window (c:=9) (by omega : 1 < t) (by decide) (cop.pow_right 2)
  · simpa only [show 2^e*3-5+8=t*9 by omega] using run 8 (by decide)
  · intro q k pr hk same
    rw [same] at eq
    rcases Nat.even_or_odd k with ev | od
    · obtain ⟨x,hx,ex⟩ := even_case pr hk ev
      exact (sq e x (by omega) hx).2 (ex ▸ eq)
    · have oddk := Nat.odd_iff.mp od
      exact exclude e q k he r pr (by omega) od eq

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a064708_R1_H1_R1.H4 := by
  intro squares tern bin rest a b ra rb edge run
  rcases edge with rfl | rfl
  · simp only [pow_one] at run
    by_cases small : b=1
    · subst b
      have h := run 0 (by decide)
      norm_num at h
    have he : 13 ≤ b := by omega
    have pp := ternary squares tern he rb run
    have ep := prime_exponent (s:=3) (by decide) (by omega : 2 ≤ b)
      (Nat.odd_iff.mpr (by omega)) pp.2
    obtain ⟨i,hi,bad⟩ := (rest b he rb ep).1 pp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    exact bad (run i (by omega))
  · simp only [pow_one] at run
    by_cases small : a=1
    · subst a
      have h := run 0 (by decide)
      norm_num at h
    have he : 13 ≤ a := by omega
    have pp := binary squares bin he ra run
    have ep := prime_exponent (s:=2) (by decide) (by omega : 2 ≤ a)
      (Nat.odd_iff.mpr (by omega)) pp
    obtain ⟨i,hi,bad⟩ := (rest a he ra ep).2 pp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    exact bad (run i (by omega))

end OMA.R_oeis_a064708_R1_H1_R1_H4_R1
