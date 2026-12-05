import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1
import Mathlib






namespace CrystalQuotientFour

theorem consecutive_squares {c b : ℕ} (hc : Odd c) (hb : Odd b)
    (hcb : c ≤ b) (h : (c+b)^2 = 4*((c+1)*(b+1))) :
    ∃ t : ℕ, c+1 = 2*t^2 ∧ b+1 = 2*(t+1)^2 := by
  obtain ⟨u, hu⟩ := hc
  obtain ⟨v, hv⟩ := hb
  have huv : u ≤ v := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huv
  have hdif : b = c + 2*d := by omega
  have h' : ((c : ℤ)+(b : ℤ))^2 = 4*(((c : ℤ)+1)*(b+1)) := by exact_mod_cast h
  have hdif' : (b : ℤ) = (c : ℤ) + 2*d := by exact_mod_cast hdif
  have hd2' : (d : ℤ)^2 = (c : ℤ)+b+1 := by
    rw [hdif'] at h' ⊢
    nlinarith only [h']
  have hd2 : d^2 = c+b+1 := by exact_mod_cast hd2'
  have hodd : Odd (d^2) := by
    rw [hd2]
    exact ⟨u+v+1, by omega⟩
  have hoddd : Odd d := Nat.Odd.of_mul_left (by simpa only [pow_two] using hodd)
  obtain ⟨t, ht⟩ := hoddd
  have ht' : (d : ℤ) = 2*(t : ℤ)+1 := by exact_mod_cast ht
  refine ⟨t, ?_, ?_⟩
  · exact_mod_cast (show (c : ℤ)+1 = 2*(t : ℤ)^2 by
      rw [ht', hdif', ht'] at hd2'
      nlinarith only [hd2'])
  · exact_mod_cast (show (b : ℤ)+1 = 2*((t : ℤ)+1)^2 by
      rw [ht', hdif', ht'] at hd2'
      nlinarith only [hd2', hdif', ht'])


theorem gcd_dvd_quotient {c b q : ℕ} (h : (c+b)^2 = q*((c+1)*(b+1))) :
    c.gcd b ∣ q := by
  have hc := Nat.gcd_dvd_left c b
  have hb := Nat.gcd_dvd_right c b
  have hs : c.gcd b ∣ (c+b)^2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left (dvd_add hc hb) _
  have ht : c.gcd b ∣ q*c*b+q*c+q*b :=
    dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc _) _)
      (dvd_mul_of_dvd_right hc _)) (dvd_mul_of_dvd_right hb _)
  refine (Nat.dvd_add_iff_right ht).mpr ?_
  convert hs using 1
  rw [h]
  ring

theorem coprime_of_quotient_four {c b : ℕ} (hc : Odd c)
    (h : (c+b)^2 = 4*((c+1)*(b+1))) : c.Coprime b := by
  change c.gcd b = 1
  have hdvd := gcd_dvd_quotient h
  have hle : c.gcd b ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hodd : Odd (c.gcd b) := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left c b
    exact Nat.Odd.of_mul_left (hk ▸ hc)
  interval_cases hval : c.gcd b <;> simp_all <;> obtain ⟨k, hk⟩ := hodd <;> omega


theorem prime_mod_eight_of_twice_square {p n t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ n) (ht : n+1 = 2*t^2) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (n : ZMod p) = 0 := by
    obtain ⟨k,rfl⟩ := hpd
    simp
  have htz : (n : ZMod p)+1 = 2*(t : ZMod p)^2 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun k : ℕ => (k : ZMod p)) ht
  rw [hn,zero_add] at htz
  apply (ZMod.exists_sq_eq_two_iff hp2).mp
  refine ⟨2*(t : ZMod p), ?_⟩
  linear_combination 2*htz

theorem prime_mod_eight_of_quotient_four {a b p : ℕ}
    (ha : Odd a) (hb : Odd b) (hab : a ≤ b)
    (hq : (a+b)^2 = 4*((a+1)*(b+1)))
    (hp : p.Prime) (hpd : p ∣ a ∨ p ∣ b) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  obtain ⟨t,hta,htb⟩ := consecutive_squares ha hb hab hq
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    rcases hpd with hd | hd
    · obtain ⟨j,hj⟩ := hd
      obtain ⟨k,hk⟩ := ha
      omega
    · obtain ⟨j,hj⟩ := hd
      obtain ⟨k,hk⟩ := hb
      omega
  rcases hpd with hpd | hpd
  · exact prime_mod_eight_of_twice_square hp hp2 hpd hta
  · exact prime_mod_eight_of_twice_square hp hp2 hpd htb


theorem largeComponent_dvd (a b : ℕ)
    (h : (a+1)*(b+1) ∣ (a+b)^2) : (b : ℤ)+1 ∣ ((a : ℤ)-1)^2 := by
  have hs : b+1 ∣ (a+b)^2 := (dvd_mul_left (b+1) (a+1)).trans h
  have hs' : (b : ℤ)+1 ∣ ((a : ℤ)+b)^2 := by exact_mod_cast hs
  have hrewrite : ((a : ℤ)-1)^2 =
      ((a : ℤ)+b)^2 - ((b : ℤ)+1)*(2*(a : ℤ)+b-1) := by ring
  rw [hrewrite]
  exact dvd_sub hs' (dvd_mul_right _ _)

private theorem odd_sum_square_conflict {u v : ℕ}
    (huv : Odd (u+v)) (h4 : (u+v)^2 = 4*((u+1)*(v+1))) : False := by
  have ho : Odd ((u+v)^2) := huv.pow
  have he : Even ((u+v)^2) := by
    refine ⟨2*((u+1)*(v+1)), ?_⟩
    rw [h4]
    ring
  obtain ⟨x,hx⟩ := ho
  obtain ⟨y,hy⟩ := he
  omega

private theorem odd_second_pair {a c m : ℕ} (hm : Odd m)
    (hac : Nat.Coprime a c)
    (h4 : (c+m*a)^2 = 4*((c+1)*(m*a+1))) : Odd c ∧ Odd (m*a) := by
  rcases Nat.even_or_odd c with hcE | hcO
  · have haO : Odd a := by
      rcases Nat.even_or_odd a with haE | haO
      · change Nat.gcd a c = 1 at hac
        obtain ⟨u,hu⟩ := haE
        obtain ⟨v,hv⟩ := hcE
        have h2a : 2 ∣ a := ⟨u, by omega⟩
        have h2c : 2 ∣ c := ⟨v, by omega⟩
        have hdiv : 2 ∣ Nat.gcd a c := Nat.dvd_gcd h2a h2c
        rw [hac] at hdiv
        norm_num at hdiv
      · exact haO
    have hmaO : Odd (m*a) := hm.mul haO
    have hsum : Odd (c+m*a) := by
      obtain ⟨u,hu⟩ := hcE
      obtain ⟨v,hv⟩ := hmaO
      exact ⟨u+v, by omega⟩
    exact (odd_sum_square_conflict hsum h4).elim
  · have hmaO : Odd (m*a) := by
      rcases Nat.even_or_odd (m*a) with hmaE | hmaO
      · have hsum : Odd (c+m*a) := by
          obtain ⟨u,hu⟩ := hcO
          obtain ⟨v,hv⟩ := hmaE
          exact ⟨u+v, by omega⟩
        exact (odd_sum_square_conflict hsum h4).elim
      · exact hmaO
    exact ⟨hcO,hmaO⟩

private theorem odd_square_mod_eight {t : ℕ} (ht : Odd t) : t^2 % 8 = 1 := by
  obtain ⟨k,hk⟩ := ht
  have hk' : t = 2*k+1 := by omega
  rcases Nat.even_or_odd k with hke | hko
  · obtain ⟨j,hj⟩ := hke
    have hj' : k = 2*j := by omega
    rw [hk',hj']
    have heq : (2*(2*j)+1)^2 = 8*(2*j^2+j)+1 := by ring
    rw [heq]
    omega
  · obtain ⟨j,hj⟩ := hko
    have hj' : k = 2*j+1 := by omega
    rw [hk',hj']
    have heq : (2*(2*j+1)+1)^2 = 8*(2*j^2+3*j+1)+1 := by ring
    rw [heq]
    omega

private theorem twice_square_mod_eight_of_even {t : ℕ} (ht : Even t) :
    2*t^2 % 8 = 0 := by
  obtain ⟨k,hk⟩ := ht
  have hk' : t = 2*k := by omega
  rw [hk']
  have heq : 2*(2*k)^2 = 8*k^2 := by ring
  rw [heq]
  omega

private theorem odd_parameter_residues {a c m t : ℕ}
    (htc : c+1 = 2*t^2) (htma : m*a+1 = 2*(t+1)^2) (ht : Odd t) :
    c % 8 = 1 ∧ (m*a) % 8 = 7 := by
  have hcmodEq := congrArg (fun n : ℕ => n % 8) htc
  have hcplus : (c+1) % 8 = 2 := by
    simpa [Nat.add_mod, Nat.mul_mod, odd_square_mod_eight ht] using hcmodEq
  have hsucc : Even (t+1) := by
    obtain ⟨k,hk⟩ := ht
    exact ⟨k+1, by omega⟩
  have hmaModEq := congrArg (fun n : ℕ => n % 8) htma
  have hmaplus : (m*a+1) % 8 = 0 := by
    simpa [Nat.add_mod, twice_square_mod_eight_of_even hsucc] using hmaModEq
  constructor <;> omega

private theorem even_parameter_residues {a c m t : ℕ}
    (htc : c+1 = 2*t^2) (htma : m*a+1 = 2*(t+1)^2) (ht : Even t) :
    c % 8 = 7 ∧ (m*a) % 8 = 1 := by
  have hcmodEq := congrArg (fun n : ℕ => n % 8) htc
  have hcplus : (c+1) % 8 = 0 := by
    simpa [Nat.add_mod, twice_square_mod_eight_of_even ht] using hcmodEq
  have hsucc : Odd (t+1) := by
    obtain ⟨k,hk⟩ := ht
    exact ⟨k, by omega⟩
  have hmaModEq := congrArg (fun n : ℕ => n % 8) htma
  have hmaplus : (m*a+1) % 8 = 2 := by
    simpa [Nat.add_mod, Nat.mul_mod, odd_square_mod_eight hsucc] using hmaModEq
  constructor <;> omega

private theorem first_quotient_ge_sixteen {a c m p t : ℕ}
    (ha : 3 ≤ a) (hm : 21 ≤ m) (htc : c+1 = 2*t^2)
    (htma : m*a+1 = 2*(t+1)^2)
    (hfirst : (a+m*c)^2 = p*((a+1)*(m*c+1))) : 16 ≤ p := by
  have hmaNat : 63 ≤ m*a := by
    calc
      63 = 21*3 := by norm_num
      _ ≤ m*3 := Nat.mul_le_mul_right 3 hm
      _ ≤ m*a := Nat.mul_le_mul_left m ha
  have ht5 : 5 ≤ t := by
    by_contra h
    have ht4 : t ≤ 4 := by omega
    nlinarith [hmaNat, htma]
  have hmZ : (21 : ℤ) ≤ m := by exact_mod_cast hm
  have haZ : (3 : ℤ) ≤ a := by exact_mod_cast ha
  have htZ : (5 : ℤ) ≤ t := by exact_mod_cast ht5
  have htcZ : (c : ℤ)+1 = 2*(t : ℤ)^2 := by exact_mod_cast htc
  have htmaZ : (m : ℤ)*(a : ℤ)+1 = 2*((t : ℤ)+1)^2 := by
    exact_mod_cast htma
  have hca2 : (m : ℤ)*(a : ℤ) ≤ 2*c := by
    nlinarith [sq_nonneg ((t : ℤ)-5)]
  have hmSq : 441 ≤ (m : ℤ)^2 := by nlinarith
  have hprod : 441*a ≤ 2*(m : ℤ)*c := by
    calc
      441*a ≤ (m : ℤ)^2*a := mul_le_mul_of_nonneg_right hmSq (by positivity)
      _ = (m : ℤ)*((m : ℤ)*a) := by ring
      _ ≤ (m : ℤ)*(2*c) := mul_le_mul_of_nonneg_left hca2 (by positivity)
      _ = 2*(m : ℤ)*c := by ring
  have hbound : 32*((a : ℤ)+1) ≤ (m : ℤ)*c := by nlinarith [hprod, haZ]
  have hden : 16*((a : ℤ)+1)*((m : ℤ)*c+1) ≤ ((m : ℤ)*c)^2 := by
    have hplus : (m : ℤ)*c+1 ≤ 2*((m : ℤ)*c) := by omega
    have hmul := mul_le_mul_of_nonneg_right hbound (by positivity : (0 : ℤ) ≤ (m : ℤ)*c)
    calc
      _ ≤ 16*((a : ℤ)+1)*(2*((m : ℤ)*c)) :=
        mul_le_mul_of_nonneg_left hplus (by positivity)
      _ = 32*((a : ℤ)+1)*((m : ℤ)*c) := by ring
      _ ≤ ((m : ℤ)*c)^2 := by nlinarith [hmul]
  have hnum : 16*((a : ℤ)+1)*((m : ℤ)*c+1) ≤
      ((a : ℤ)+(m : ℤ)*c)^2 := by nlinarith [hden]
  have hfirstZ : ((a : ℤ)+(m : ℤ)*c)^2 =
      (p : ℤ)*(((a : ℤ)+1)*((m : ℤ)*c+1)) := by exact_mod_cast hfirst
  have hmul : 16*(((a : ℤ)+1)*((m : ℤ)*c+1)) ≤
      (p : ℤ)*(((a : ℤ)+1)*((m : ℤ)*c+1)) := by
    rw [← hfirstZ]
    nlinarith [hnum]
  have hpZ : (16 : ℤ) ≤ p :=
    le_of_mul_le_mul_right hmul (by positivity : (0 : ℤ) <
      (((a : ℤ)+1)*((m : ℤ)*c+1)))
  exact_mod_cast hpZ

end CrystalQuotientFour

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1

open Arxiv.«1601.03081»
open CrystalQuotientFour


def H1 : Prop :=
  ∀ a c m p t : ℕ, a < c → 21 ≤ m → Odd m → a.Coprime c →
    c ≤ m*a → 3 ≤ a → 5 ≤ c →
    (a+m*c)^2 = p*((a+1)*(m*c+1)) →
    (c+m*a)^2 = 4*((c+1)*(m*a+1)) →
    c+1 = 2*t^2 → m*a+1 = 2*(t+1)^2 → Nat.Coprime c (m*a) →
    (∀ ell : ℕ, ell.Prime → ell ∣ m ∨ ell ∣ c ∨ ell ∣ (m*a) →
      ell % 8 = 1 ∨ ell % 8 = 7) →
    ((m*c : ℤ)+1) ∣ ((a : ℤ)-1)^2 → 16 ≤ p →
    c % 8 = 1 ∧ (m*a) % 8 = 7 → Odd t → False


def H2 : Prop :=
  ∀ a c m p t : ℕ, a < c → 21 ≤ m → Odd m → a.Coprime c →
    c ≤ m*a → 3 ≤ a → 5 ≤ c →
    (a+m*c)^2 = p*((a+1)*(m*c+1)) →
    (c+m*a)^2 = 4*((c+1)*(m*a+1)) →
    c+1 = 2*t^2 → m*a+1 = 2*(t+1)^2 → Nat.Coprime c (m*a) →
    (∀ ell : ℕ, ell.Prime → ell ∣ m ∨ ell ∣ c ∨ ell ∣ (m*a) →
      ell % 8 = 1 ∨ ell % 8 = 7) →
    ((m*c : ℤ)+1) ∣ ((a : ℤ)-1)^2 → 16 ≤ p →
    c % 8 = 7 ∧ (m*a) % 8 = 1 → Even t → False

theorem main : H1 → H2 →
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1.H1 := by
  intro hodd heven a c m p q hm hmo hcop hac hca ha hc hfirst hsecond hq4
  by_cases heq : a = c
  · subst c
    have hden : 0 < (a+1)*(m*a+1) := by positivity
    have hmul : p*((a+1)*(m*a+1)) = q*((a+1)*(m*a+1)) := by
      calc
        _ = (a+m*a)^2 := hfirst.symm
        _ = q*((a+1)*(m*a+1)) := hsecond
    exact Nat.eq_of_mul_eq_mul_right hden hmul
  · have hac' : a < c := lt_of_le_of_ne hac heq
    have hq : (c+m*a)^2 = 4*((c+1)*(m*a+1)) := by
      simpa [hq4] using hsecond
    have hoddPair := odd_second_pair hmo hcop hq
    obtain ⟨t,htc,htma⟩ := consecutive_squares hoddPair.1 hoddPair.2
      hca hq
    have hcopma := coprime_of_quotient_four hoddPair.1 hq
    have hdivFirst : (a+1)*(m*c+1) ∣ (a+m*c)^2 :=
      ⟨p, by rw [hfirst]; ring⟩
    have hnormalized := largeComponent_dvd a (m*c) hdivFirst
    have hp16 := first_quotient_ge_sixteen ha hm htc htma hfirst
    have hprime : ∀ ell : ℕ, ell.Prime → ell ∣ m ∨ ell ∣ c ∨ ell ∣ (m*a) →
        ell % 8 = 1 ∨ ell % 8 = 7 := by
      intro ell hp hdiv
      apply prime_mod_eight_of_quotient_four hoddPair.1 hoddPair.2
        hca hq hp
      rcases hdiv with hmdiv | hcdiv | hmadiv
      · exact Or.inr (dvd_mul_of_dvd_left hmdiv a)
      · exact Or.inl hcdiv
      · exact Or.inr hmadiv
    rcases Nat.even_or_odd t with htE | htO
    · have hres := even_parameter_residues htc htma htE
      exact (heven a c m p t hac' hm hmo hcop hca ha hc hfirst hq htc htma
        hcopma hprime hnormalized hp16 hres htE).elim
    · have hres := odd_parameter_residues htc htma htO
      exact (hodd a c m p t hac' hm hmo hcop hca ha hc hfirst hq htc htma
        hcopma hprime hnormalized hp16 hres htO).elim

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1



namespace OMA.CrystalQ4Odd

def chk (m t : ℕ) : Bool :=
  !(decide (21 ≤ m) && decide ((2*t^2+4*t+1) % m = 0) && decide (3*m ≤ 2*t^2+4*t+1) &&
    decide (((2*t^2+4*t+1)/m - 1)^2 % (2*m*t^2 - m + 1) = 0))

lemma fin_all : (List.range 38).all (fun m => (List.range 148).all (fun t => chk m t)) = true := by
  decide +kernel

lemma fin_check (m t : ℕ) (hm38 : m < 38) (ht : t < 148) (hm : 21 ≤ m)
    (hd : m ∣ 2*t^2+4*t+1) (h3 : 3*m ≤ 2*t^2+4*t+1)
    (hX : (2*m*t^2 - m + 1) ∣ ((2*t^2+4*t+1)/m - 1)^2) : False := by
  have h := fin_all
  rw [List.all_eq_true] at h
  have h1 := h m (List.mem_range.mpr hm38)
  rw [List.all_eq_true] at h1
  have h2 := h1 t (List.mem_range.mpr ht)
  simp only [chk, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h2
  rcases h2 with ((h2 | h2) | h2) | h2
  · exact h2 hm
  · exact h2 (Nat.mod_eq_zero_of_dvd hd)
  · exact h2 h3
  · exact h2 (Nat.mod_eq_zero_of_dvd hX)

set_option maxHeartbeats 1600000 in

theorem core_int (M T A C : ℤ) (hM21 : 21 ≤ M) (hT2 : 2 ≤ T) (hA3 : 3 ≤ A) (hAC : A + 1 ≤ C)
    (hC : C = 2*T^2 - 1) (hMA : M*A = 2*T^2 + 4*T + 1)
    (hdiv : (M*C + 1) ∣ (A-1)^2) : T < 4*(M-1) ∧ M ≤ 37 := by
  have hM0 : (0:ℤ) ≤ M := by linarith
  have hT0 : (0:ℤ) ≤ T := by linarith
  have hXeq : M*C + 1 = 2*M*T^2 - M + 1 := by rw [hC]; ring
  rw [hXeq] at hdiv
  have hXpos : 0 < 2*M*T^2 - M + 1 := by nlinarith [mul_nonneg hM0 (sq_nonneg T)]
  have hY : M^2*(A-1) = (2*M*T^2 - M + 1) + (4*M*T - (M-1)^2) := by
    linear_combination M * hMA
  have hdY : (2*M*T^2 - M + 1) ∣ (4*M*T - (M-1)^2)^2 := by
    have h1 : (4*M*T - (M-1)^2)^2 = M^4*(A-1)^2
        - (2*M*T^2 - M + 1)*(2*M^2*(A-1) - (2*M*T^2 - M + 1)) := by
      have : 4*M*T - (M-1)^2 = M^2*(A-1) - (2*M*T^2 - M + 1) := by linarith
      rw [this]; ring
    rw [h1]
    exact dvd_sub (dvd_mul_of_dvd_right hdiv _) (dvd_mul_right _ _)
  have hYZ : (M-1)*(8*M*(M-1)*T - 8*M - (M-1)^3)
      = 8*M*(2*M*T^2 - M + 1) - (4*M*T - (M-1)^2)^2 := by ring
  have hdZ : (2*M*T^2 - M + 1) ∣ (M-1)*(8*M*(M-1)*T - 8*M - (M-1)^3) := by
    rw [hYZ]; exact dvd_sub (dvd_mul_left _ _) hdY
  obtain ⟨w, hw⟩ := hdZ
  have hw1 : w + 1 = M * ((M-1)*(8*(M-1)*T - 8) - (M-2)*((M-1)^2+1) - (2*T^2-1)*w) := by
    linear_combination (-1 : ℤ) * hw
  have hTlt : T < 4*(M-1) := by
    by_contra hcon
    have hcon' : 4*(M-1) ≤ T := not_lt.mp hcon
    have hM1pos : (0:ℤ) < M - 1 := by linarith
    rcases le_or_gt 1 ((M-1)*(8*(M-1)*T - 8) - (M-2)*((M-1)^2+1) - (2*T^2-1)*w) with h1 | h0
    · have hwge : M - 1 ≤ w := by
        have := mul_le_mul_of_nonneg_left h1 hM0
        linarith
      have h2 : (2*M*T^2 - M + 1)*(M-1) ≤ (2*M*T^2 - M + 1)*w :=
        mul_le_mul_of_nonneg_left hwge hXpos.le
      have h3 : (M-1)*(2*M*T^2 - M + 1) ≤ (M-1)*(8*M*(M-1)*T - 8*M - (M-1)^3) := by
        rw [hw]; linarith
      have hZX := le_of_mul_le_mul_left h3 hM1pos
      have h4 := mul_nonneg (mul_nonneg hM0 hT0) (sub_nonneg.2 hcon')
      have h5 : (0:ℤ) < (M-1)^3 := by positivity
      nlinarith [h4, h5]
    · have hwle : w ≤ -1 := by
        have h0' : (M-1)*(8*(M-1)*T - 8) - (M-2)*((M-1)^2+1) - (2*T^2-1)*w ≤ 0 := by linarith
        have := mul_le_mul_of_nonneg_left h0' hM0
        linarith
      have h2 : (2*M*T^2 - M + 1)*w ≤ (2*M*T^2 - M + 1)*(-1) :=
        mul_le_mul_of_nonneg_left hwle hXpos.le
      have hZneg : 8*M*(M-1)*T - 8*M - (M-1)^3 < 0 := by
        by_contra hz
        have hz' : 0 ≤ 8*M*(M-1)*T - 8*M - (M-1)^3 := not_lt.mp hz
        have := mul_nonneg hM1pos.le hz'
        linarith
      have h4 := mul_nonneg (mul_nonneg hM0 hM1pos.le) (sub_nonneg.2 hcon')
      have h400 : (400:ℤ) ≤ (M-1)^2 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_right h400 (by linarith : (0:ℤ) ≤ 31*M+1)
      nlinarith [h4, h5]
  refine ⟨hTlt, ?_⟩
  by_contra hcon
  have hM38 : 38 ≤ M := by omega
  have hA1 : 0 < A - 1 := by linarith
  have hXle : 2*M*T^2 - M + 1 ≤ (A-1)^2 := Int.le_of_dvd (by positivity) hdiv
  have hN : M*(A-1) = 2*T^2+4*T+1-M := by linear_combination hMA
  have hNpos : 0 < 2*T^2+4*T+1-M := by rw [← hN]; exact mul_pos (by linarith) hA1
  have h1 : M^2 * (2*M*T^2 - M + 1) ≤ (2*T^2+4*T+1-M)^2 := by
    rw [← hN, mul_pow]
    exact mul_le_mul_of_nonneg_left hXle (sq_nonneg M)
  have h2 : (2*T^2+4*T+1-M)^2 ≤ (2*T*(T+2))^2 := by
    apply pow_le_pow_left₀ hNpos.le; nlinarith
  have h3 : (T+2)^2 ≤ (4*M-3)^2 := by
    apply pow_le_pow_left₀ (by linarith); linarith
  have hT2pos : 0 < T^2 := by positivity
  have h3' : (2*T*(T+2))^2 ≤ 4*T^2*(4*M-3)^2 := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℤ) ≤ 4*T^2)
    nlinarith [this]
  have h4 : M^3*(2*T^2-1) ≤ M^2 * (2*M*T^2 - M + 1) := by
    have h4e : M^2 * (2*M*T^2 - M + 1) - M^3*(2*T^2-1) = M^2 := by ring
    linarith [sq_nonneg M]
  have h5 : 7*T^2 ≤ 4*(2*T^2 - 1) := by nlinarith
  have hM3 : (0:ℤ) < M^3 := by positivity
  have h7 : 7*M^3*T^2 ≤ 4*(M^3*(2*T^2-1)) := by
    have := mul_le_mul_of_nonneg_left h5 hM3.le
    nlinarith [this]
  have key : 7*M^3*T^2 ≤ 16*T^2*(4*M-3)^2 := by linarith
  have h6 : 16*(4*M-3)^2 < 7*M^3 := by nlinarith [mul_le_mul_of_nonneg_right hM38 (sq_nonneg M)]
  have := mul_pos (sub_pos.2 h6) hT2pos
  nlinarith [this]


theorem core (a c m t : ℕ) (hac : a < c) (hm : 21 ≤ m) (ha : 3 ≤ a) (hc : 5 ≤ c)
    (hct : c+1 = 2*t^2) (hmat : m*a+1 = 2*(t+1)^2)
    (hdiv : ((m*c : ℤ)+1) ∣ ((a : ℤ)-1)^2) : False := by
  have ht2 : 2 ≤ t := by
    by_contra h
    have : t ≤ 1 := by omega
    interval_cases t <;> omega
  have hC : (c : ℤ) = 2*(t:ℤ)^2 - 1 := by
    have : ((c+1 : ℕ) : ℤ) = ((2*t^2 : ℕ) : ℤ) := by rw [hct]
    push_cast at this; linarith
  have hMA : (m : ℤ)*(a : ℤ) = 2*(t:ℤ)^2 + 4*(t:ℤ) + 1 := by
    have : ((m*a+1 : ℕ) : ℤ) = ((2*(t+1)^2 : ℕ) : ℤ) := by rw [hmat]
    push_cast at this; linarith
  obtain ⟨hT, hM⟩ := core_int (m:ℤ) (t:ℤ) (a:ℤ) (c:ℤ) (by exact_mod_cast hm)
    (by exact_mod_cast ht2) (by exact_mod_cast ha) (by exact_mod_cast hac) hC hMA hdiv
  have hm38 : m < 38 := by omega
  have ht148 : t < 148 := by omega
  have hnat : m * a = 2*t^2+4*t+1 := by nlinarith
  have hdvd : m ∣ 2*t^2+4*t+1 := ⟨a, hnat.symm⟩
  have hadiv : (2*t^2+4*t+1)/m = a := by rw [← hnat]; exact Nat.mul_div_cancel_left a (by omega)
  have h3m : 3*m ≤ 2*t^2+4*t+1 := by rw [← hnat]; nlinarith
  apply fin_check m t hm38 ht148 hm hdvd h3m
  rw [hadiv]
  have hle : m ≤ 2*m*t^2 := by nlinarith [Nat.pos_of_ne_zero (by omega : t ≠ 0)]
  have hcast : ((2*m*t^2 - m + 1 : ℕ) : ℤ) = (m:ℤ)*(c:ℤ) + 1 := by
    rw [hC]; push_cast [Nat.cast_sub hle]; ring
  have hcast2 : (((a-1)^2 : ℕ) : ℤ) = ((a:ℤ)-1)^2 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ a)]; ring
  exact Int.natCast_dvd_natCast.mp (by rw [hcast, hcast2]; exact hdiv)

end OMA.CrystalQ4Odd


theorem h1_proved : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro a c m p t hac hm _ _ _ ha hc _ _ hct hmat _ _ hdiv _ _ _
  exact OMA.CrystalQ4Odd.core a c m t hac hm ha hc hct hmat hdiv






namespace CrystalFinite

lemma step1 (m s a w : ℤ) (h1 : m*a = 2*s^2 - 1)
    (hw : (a-1)^2 = (2*m*s^2 - 4*m*s + m + 1) * w) :
    ∃ j : ℤ, 8*m*s*(m-1)^2 - (m+1)^4 + 8*m*(m+1) = (2*m*s^2 - 4*m*s + m + 1) * j :=
  ⟨8*m - m^4*w + (2*m*s^2 - 4*m*s + m + 1) + 2*(4*m*s - (m+1)^2), by
    linear_combination (-m^4) * hw
      + m*(m^2*(a-1) + (2*m*s^2 - 4*m*s + m + 1) + (4*m*s - (m+1)^2)) * h1⟩

lemma key (m s a : ℤ) (hm : 21 ≤ m) (h1 : m*a = 2*s^2 - 1)
    (hdiv : (2*m*s^2 - 4*m*s + m + 1) ∣ (a-1)^2) : s ≤ 4*m := by
  by_contra hlt0
  have hlt : 4*m < s := not_le.mp hlt0
  obtain ⟨w, hw⟩ := hdiv
  obtain ⟨j, hR⟩ := step1 m s a w h1 hw
  have hm0 : (0:ℤ) ≤ m := by linarith
  have hm1 : (0:ℤ) ≤ m - 1 := by linarith
  have hs0 : (0:ℤ) ≤ s := by linarith
  have hms : (0:ℤ) ≤ m*s := mul_nonneg hm0 hs0
  have p2 : (0:ℤ) ≤ m*s*(s-2) := mul_nonneg hms (by linarith)
  have hD : (0:ℤ) < 2*m*s^2 - 4*m*s + m + 1 := by linarith [p2]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, j + 1 = m * k :=
    ⟨(8*s*(m-1)^2 + 8*(m+1) - (m^3+4*m^2+6*m+4)) - j*(2*s^2 - 4*s + 1), by
      linear_combination (-1 : ℤ) * hR⟩
  rcases le_or_gt k 0 with hk0 | hk0
  · have hmk : m * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm0 hk0
    have hj : j ≤ -1 := by linarith
    have hB : (2*m*s^2 - 4*m*s + m + 1) * j ≤ (2*m*s^2 - 4*m*s + m + 1) * (-1) :=
      mul_le_mul_of_nonneg_left hj hD.le
    have p1 : (0:ℤ) ≤ m*(m-1)^2*(s-m) :=
      mul_nonneg (mul_nonneg hm0 (sq_nonneg (m-1))) (by linarith)
    have h3 : (m+1)^2 ≤ 2*(m*(m-1)) := by
      linarith [mul_nonneg (show (0:ℤ) ≤ m - 21 by linarith) hm0]
    have h4 : (m+1)^2*(m+1)^2 ≤ (2*(m*(m-1)))*(2*(m*(m-1))) :=
      mul_le_mul h3 h3 (sq_nonneg (m+1))
        (mul_nonneg (by norm_num) (mul_nonneg hm0 hm1))
    linarith [hR, hB, p1, p2, h4, sq_nonneg (m*(m-1)), sq_nonneg m, hm]
  · have hk1 : (1:ℤ) ≤ k := by omega
    have hmk : m * 1 ≤ m * k := mul_le_mul_of_nonneg_left hk1 hm0
    have hj : m - 1 ≤ j := by linarith
    have hA : (2*m*s^2 - 4*m*s + m + 1) * (m-1) ≤ (2*m*s^2 - 4*m*s + m + 1) * j :=
      mul_le_mul_of_nonneg_left hj hD.le
    have q1 : (0:ℤ) ≤ m*s*(m-1)*(s-(4*m-2)) :=
      mul_nonneg (mul_nonneg hms hm1) (by linarith)
    have ha : (484:ℤ) ≤ (m+1)^2 := by
      linarith [mul_nonneg (show (0:ℤ) ≤ m - 21 by linarith) (show (0:ℤ) ≤ m + 23 by linarith)]
    have hb : 484 * (m+1)^2 ≤ (m+1)^2 * (m+1)^2 :=
      mul_le_mul_of_nonneg_right ha (sq_nonneg (m+1))
    linarith [hR, hA, q1, hb, sq_nonneg m, hm]

lemma big (m s a : ℤ) (hm : 129 ≤ m) (hs0 : 0 ≤ s) (hs : s ≤ 4*m) (ha : 3 ≤ a)
    (h1 : m*a = 2*s^2 - 1) (hdiv : (2*m*s^2 - 4*m*s + m + 1) ∣ (a-1)^2) : False := by
  have hm0 : (0:ℤ) ≤ m := by linarith
  have hma3 : m*3 ≤ m*a := mul_le_mul_of_nonneg_left ha hm0
  have hs3 : 3 ≤ s := by
    by_contra hlt
    have hlt' : s ≤ 2 := by omega
    have h4 : s^2 ≤ 4 := by
      linarith [mul_nonneg (show (0:ℤ) ≤ 2 - s by linarith) (show (0:ℤ) ≤ 2 + s by linarith)]
    linarith
  have hapos : (0:ℤ) < (a-1)^2 := pow_pos (by linarith) 2
  have hDle : 2*m*s^2 - 4*m*s + m + 1 ≤ (a-1)^2 := Int.le_of_dvd hapos hdiv
  have pa : (0:ℤ) ≤ (m-32)*s*(s-3) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have pb : (0:ℤ) ≤ (m-96)*s := mul_nonneg (by linarith) (by linarith)
  have hDbig : 64*s^2 ≤ 2*m*s^2 - 4*m*s + m + 1 := by linarith [pa, pb]
  have h64 : m^2*(64*s^2) ≤ m^2*(2*m*s^2 - 4*m*s + m + 1) :=
    mul_le_mul_of_nonneg_left hDbig (sq_nonneg m)
  have hD2 : m^2*(2*m*s^2 - 4*m*s + m + 1) ≤ m^2*(a-1)^2 :=
    mul_le_mul_of_nonneg_left hDle (sq_nonneg m)
  have e : m^2*(a-1)^2 = (2*s^2-1-m)^2 := by
    linear_combination (m*a - m + (2*s^2 - 1 - m)) * h1
  have hpos : (0:ℤ) < (1+m)*(4*s^2-1-m) := mul_pos (by linarith) (by linarith)
  have hs2 : s^2 ≤ 16*m^2 := by
    linarith [mul_nonneg (show (0:ℤ) ≤ 4*m - s by linarith) (show (0:ℤ) ≤ 4*m + s by linarith)]
  have hs4 : s^2*s^2 ≤ s^2*(16*m^2) := mul_le_mul_of_nonneg_left hs2 (sq_nonneg s)
  linarith [h64, hD2, e, hpos, hs4]

def chk (m t : ℕ) : Bool :=
  decide (¬ ((2*((t+1)*(t+1)) - 1) % m = 0 ∧ 3 ≤ (2*((t+1)*(t+1)) - 1)/m ∧
    (((2*((t+1)*(t+1)) - 1)/m - 1)*((2*((t+1)*(t+1)) - 1)/m - 1)) % (m*(2*(t*t) - 1) + 1) = 0))

def allT (m : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => chk m n && allT m n

def allM : ℕ → Bool
  | 0 => true
  | n+1 => (decide (n < 21) || allT n (4*n)) && allM n

lemma allT_sound (m : ℕ) : ∀ n, allT m n = true → ∀ t, t < n → chk m t = true := by
  intro n
  induction n with
  | zero => intro _ t ht; omega
  | succ n ih =>
    intro h t ht
    have h2 : (chk m n && allT m n) = true := h
    rw [Bool.and_eq_true] at h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h' | h'
    · exact ih h2.2 t h'
    · rw [h']; exact h2.1

lemma allM_sound : ∀ n, allM n = true → ∀ m, m < n → 21 ≤ m → allT m (4*m) = true := by
  intro n
  induction n with
  | zero => intro _ m hm _; omega
  | succ n ih =>
    intro h m hm h21
    have h2 : ((decide (n < 21) || allT n (4*n)) && allM n) = true := h
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h' | h'
    · exact ih h2.2 m h' h21
    · subst h'
      rcases h2.1 with h3 | h3
      · omega
      · exact h3

lemma allM_ok : allM 129 = true := by decide +kernel

lemma core (a c m t : ℕ) (hm : 21 ≤ m) (ha : 3 ≤ a) (hc : c+1 = 2*t^2)
    (hma : m*a+1 = 2*(t+1)^2) (hdivZ : (m:ℤ)*(c:ℤ) + 1 ∣ ((a:ℤ)-1)^2) : False := by
  have hcz : (c:ℤ) + 1 = 2*(t:ℤ)^2 := by exact_mod_cast hc
  have hmaz : (m:ℤ)*a + 1 = 2*((t:ℤ)+1)^2 := by exact_mod_cast hma
  have hma' : (m:ℤ)*(a:ℤ) = 2*((t:ℤ)+1)^2 - 1 := by linarith
  have hdiv' : (2*(m:ℤ)*((t:ℤ)+1)^2 - 4*(m:ℤ)*((t:ℤ)+1) + (m:ℤ) + 1) ∣ ((a:ℤ)-1)^2 := by
    have e : 2*(m:ℤ)*((t:ℤ)+1)^2 - 4*(m:ℤ)*((t:ℤ)+1) + (m:ℤ) + 1 = (m:ℤ)*(c:ℤ) + 1 := by
      have hc2 : (c:ℤ) = 2*(t:ℤ)^2 - 1 := by linarith
      rw [hc2]; ring
    rw [e]; exact hdivZ
  have hs := key (m:ℤ) ((t:ℤ)+1) (a:ℤ) (by exact_mod_cast hm) hma' hdiv'
  by_cases hm' : m ≤ 128
  · have ht : t < 4*m := by omega
    have h1 := allT_sound m (4*m) (allM_sound 129 allM_ok m (by omega) hm) t ht
    unfold chk at h1
    have h2 := of_decide_eq_true h1
    have hsq1 : (t+1)^2 = (t+1)*(t+1) := pow_two _
    have hsq0 : t^2 = t*t := pow_two _
    have e1 : 2*((t+1)*(t+1)) - 1 = m*a := by omega
    have e2 : 2*(t*t) - 1 = c := by omega
    have hmpos : 0 < m := by omega
    have hdn : m*c+1 ∣ (a-1)*(a-1) := by
      have ha1 : ((a - 1 : ℕ) : ℤ) = (a:ℤ) - 1 := by omega
      have e3 : (((a-1)*(a-1) : ℕ) : ℤ) = ((a:ℤ)-1)^2 := by
        rw [Nat.cast_mul, ha1, pow_two]
      have e4 : ((m*c+1 : ℕ) : ℤ) = (m:ℤ)*(c:ℤ)+1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      apply Int.natCast_dvd_natCast.mp
      rw [e3, e4]; exact hdivZ
    refine h2 ⟨?_, ?_, ?_⟩
    · rw [e1]; exact Nat.mul_mod_right m a
    · rw [e1, Nat.mul_div_cancel_left a hmpos]; exact ha
    · rw [e1, e2, Nat.mul_div_cancel_left a hmpos]; exact Nat.mod_eq_zero_of_dvd hdn
  · exact big (m:ℤ) ((t:ℤ)+1) (a:ℤ) (by omega) (by omega) hs (by omega) hma' hdiv'

end CrystalFinite


theorem h2_proved : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro a c m p t hac hm hmo hcop hca ha hc hfirst hsecond hct hmat hcop2 hprime hdiv hp hres hte
  exact CrystalFinite.core a c m t hm ha hct hmat (by exact_mod_cast hdiv)

theorem OMA.solution :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1.H1 :=
  OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1.main h1_proved h2_proved
