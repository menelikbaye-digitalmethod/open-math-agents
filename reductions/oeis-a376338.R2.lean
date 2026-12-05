import OMAStatements.S_oeis_a376338
import Mathlib

/-! The prime-power obstruction for OEIS A376338. The reverse inclusion was
already established by @loopstudioapp in PR 93610. -/

namespace OMA.R_oeis_a376338_R2

open OMA.S_oeis_a376338

/-- Odd composite terms among the remaining prime powers. -/
def H1 : Prop := ∀ p e : ℕ, p.Prime → p % 4 = 3 → 2 ≤ e →
  (p^e+1).totient + 1 = p^(e-1)*((p-1)/2) → p^e = 49

/-- Twice an odd prime power cannot meet the remaining totient equation. -/
def H2 : Prop := ∀ p e : ℕ, p.Prime → p % 4 = 3 → 0 < e →
  (2*p^e+1).totient + 1 ≠ p^(e-1)*((p-1)/2)

lemma term_iff (k : ℕ) : IsTerm k ↔ 1 ≤ k ∧ k.totient = 2*((k+1).totient+1) := by
  unfold IsTerm
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have eq : (k.totient : ℚ) = 2*((k+1).totient+1) := by linarith
    exact_mod_cast eq
  · have eq : (k.totient : ℚ) = 2*((k+1).totient+1) := by exact_mod_cast h
    linarith

lemma term_large {k : ℕ} (hk : IsTerm k) : 5 ≤ k := by
  by_contra! small
  rw [term_iff] at hk
  interval_cases k <;> revert hk <;> decide

lemma prime_shape {k : ℕ} (hk : IsTerm k) (hp : k.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ k = 4*p-1 := by
  have big := term_large hk
  have eq := ((term_iff k).mp hk).2
  rw [Nat.totient_prime hp] at eq
  obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
  let u := t+1
  have sum : k+1=2*u := by dsimp [u]; omega
  have bu : 2<u := by omega
  rw [sum] at eq
  have even_u : Even u := by
    rcases Nat.even_or_odd u with he|ho
    · exact he
    · rw [Nat.totient_two_mul_of_odd ho] at eq
      obtain ⟨d,hd⟩ := Nat.totient_even bu
      obtain ⟨c,hc⟩ := ho
      omega
  obtain ⟨v,hv⟩ := even_u
  have uv : u=2*v := by omega
  rw [Nat.totient_two_mul_of_even ⟨v,hv⟩] at eq
  have odd_v : Odd v := by
    obtain ⟨d,hd⟩ := Nat.totient_even bu
    exact ⟨d, by omega⟩
  rw [uv, Nat.totient_two_mul_of_odd odd_v] at eq
  obtain ⟨c,hc⟩ := odd_v
  exact ⟨v,(Nat.totient_eq_iff_prime (by omega)).mp (by omega),by omega,by omega⟩

/-- When four does not divide the totient of an odd t>1, all its prime
divisors coincide, and their common residue is three modulo four. -/
lemma odd_shape {t : ℕ} (ht : 1<t) (ho : Odd t) (small : ¬4 ∣ t.totient) :
    ∃ p e : ℕ, p.Prime ∧ p%4=3 ∧ 0<e ∧ p^e=t := by
  have big {p : ℕ} (hp : p.Prime) (hd : p ∣ t) : 2<p := by
    have := hp.two_le
    have ne : p≠2 := fun h => ho.not_two_dvd_nat (h ▸ hd)
    omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show t≠1 by omega)
  have uniq : ∀ q : ℕ, q.Prime ∧ q ∣ t → q=p := by
    rintro q ⟨hq,dq⟩
    by_contra ne
    have cop := (Nat.coprime_primes hq hp).mpr ne
    have div := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd dq hd)
    rw [Nat.totient_mul cop] at div
    exact small ((mul_dvd_mul (Nat.totient_even (big hq dq)).two_dvd
      (Nat.totient_even (big hp hd)).two_dvd).trans div)
  have pp := isPrimePow_iff_unique_prime_dvd.mpr ⟨p,⟨hp,hd⟩,uniq⟩
  obtain ⟨q,e,hq,he,hpow⟩ := (isPrimePow_nat_iff t).mp pp
  have dq : q ∣ t := hpow ▸ dvd_pow_self q he.ne'
  have qp := uniq q ⟨hq,dq⟩
  subst q
  have dt := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime hp] at dt
  have bad : ¬ 4 ∣ p-1 := fun h => small (h.trans dt)
  obtain ⟨r,hr⟩ := hp.odd_of_ne_two (by have := big hp hd; omega)
  exact ⟨p,e,hp,by omega,he,hpow⟩

lemma listed_prime {k p : ℕ} (hk : k.Prime) (hp : p.Prime) (ne : p ≠ 2)
    (eq : k=4*p-1) : IsTerm k := by
  have := hp.two_le
  have cop : Nat.Coprime 4 p := ((Nat.coprime_primes hp Nat.prime_two).mpr ne).pow_right 2 |>.symm
  apply (term_iff k).mpr
  rw [Nat.totient_prime hk, show k+1=4*p by omega, Nat.totient_mul cop,
    show Nat.totient 4=2 by decide, Nat.totient_prime hp]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a376338.main := by
  intro oddCase twiceCase
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · intro hk
    by_cases prime : k.Prime
    · exact Or.inr ⟨prime,prime_shape hk prime⟩
    have big := term_large hk
    have eq := ((term_iff k).mp hk).2
    obtain ⟨d,hd⟩ := Nat.totient_even (show 2<k+1 by omega)
    have small : ¬4 ∣ k.totient := by omega
    have half {p e a : ℕ} (hp : p.Prime) (hr : p%4=3) (he : 0<e)
        (same : (p^e).totient=2*a) : a=p^(e-1)*((p-1)/2) := by
      rw [Nat.totient_prime_pow hp he] at same
      have h : p-1=((p-1)/2)*2 := by omega
      rw [h, ← Nat.mul_assoc] at same
      omega
    rcases Nat.even_or_odd k with evenK|oddK
    · obtain ⟨t,ht⟩ := evenK
      have kt : k=2*t := by omega
      have bt : 2<t := by omega
      rcases Nat.even_or_odd t with et|ot
      · exfalso
        rw [kt, Nat.totient_two_mul_of_even et] at small
        obtain ⟨c,hc⟩ := Nat.totient_even bt
        omega
      · rw [kt,Nat.totient_two_mul_of_odd ot] at small eq
        obtain ⟨p,e,hp,hr,he,rfl⟩ := odd_shape (by omega) ot small
        exact False.elim (twiceCase p e hp hr he (half hp hr he eq))
    · obtain ⟨p,e,hp,hr,he,rfl⟩ := odd_shape (by omega) oddK small
      have ge : 2≤e := by
        by_contra! h
        have := (show e=1 by omega)
        exact prime (by simpa [this] using hp)
      exact Or.inl (oddCase p e hp hr ge (half hp hr he eq))
  · rintro (rfl|⟨hk,p,hp,ne,eq⟩)
    · apply (term_iff 49).mpr
      decide
    · exact listed_prime hk hp ne eq

end OMA.R_oeis_a376338_R2
