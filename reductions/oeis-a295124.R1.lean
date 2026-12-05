import OMAStatements.S_oeis_a295124
import Mathlib.NumberTheory.PrimesCongruentOne

namespace OMA.R_oeis_a295124_R1

/-- Large-prime local avoidance for the two linear forms attached to every factor pair. -/
def H1 : Prop := ∀ k : ℕ, Odd k → Squarefree k →
  ∀ l : ℕ, l.Prime → 2^(k.primeFactorsList.length+1)+1 < l →
  ∃ t : ℕ, ¬l∣t ∧ ∀ d e : ℕ, k=d*e → ¬l∣2*d+e*t ∧ ¬l∣2*d*t+e

/-- A one-variable simultaneous-prime principle for these admissible tuples. -/
def H2 : Prop := ∀ k : ℕ, Odd k → Squarefree k →
  (∀ l : ℕ, l.Prime → ∃ t : ℕ, ¬l∣t ∧ ∀ d e : ℕ, k=d*e →
    ¬l∣2*d+e*t ∧ ¬l∣2*d*t+e) →
  ∃ q : ℕ, q.Prime ∧ k<q ∧ ∀ d e : ℕ, k=d*e → (2*d+e*q).Prime ∧ (2*d*q+e).Prime

lemma necessary {k : ℕ} (hk : 0<k) (h : ∀ d e : ℕ, k=d*e → (2*d+e).Prime) :
    Odd k ∧ Squarefree k := by
  constructor
  · have prime := h 1 k (by simp)
    have odd := prime.odd_of_ne_two (by omega)
    obtain ⟨t,ht⟩ := odd
    exact ⟨t-1,by omega⟩
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp div
    obtain ⟨t,et⟩ := div
    have prime := h p (p*t) (by rw [et]; ring)
    have divides : p ∣ 2*p+p*t := ⟨2+t,by ring⟩
    have eq := (Nat.dvd_prime prime).mp divides
    have := hp.two_le
    omega

lemma split_divisor {k q d : ℕ} (hq : q.Prime) (h : d ∣ k*q) :
    d∣k ∨ ∃ e : ℕ, e∣k ∧ d=q*e := by
  by_cases div : q∣d
  · obtain ⟨e,rfl⟩ := div
    rw [Nat.mul_comm k q] at h
    exact Or.inr ⟨e,Nat.dvd_of_mul_dvd_mul_left hq.pos h,rfl⟩
  · exact Or.inl ((hq.coprime_iff_not_dvd.mpr div).symm.dvd_of_dvd_mul_right h)

lemma length_mul_prime {k q : ℕ} (hk : 0<k) (hq : q.Prime) :
    (k*q).primeFactorsList.length = k.primeFactorsList.length+1 := by
  simpa [Nat.primeFactorsList_prime hq] using
    (Nat.perm_primeFactorsList_mul hk.ne' hq.ne_zero).length_eq

/-- Arbitrarily many distinct primes may be chosen so that every divisor of their
product is 1 modulo a prescribed modulus. -/
lemma seed (M : ℕ) (hm : M≠0) (n : ℕ) :
    ∃ k : ℕ, Odd k ∧ Squarefree k ∧ k.primeFactorsList.length=n ∧
      ∀ d : ℕ, d∣k → d ≡ 1 [MOD M] := by
  induction n with
  | zero =>
    exact ⟨1,by decide,by simp,by simp,fun d hd => by rw [Nat.eq_one_of_dvd_one hd]⟩
  | succ n ih =>
    obtain ⟨k,hk,sq,len,modk⟩ := ih
    obtain ⟨q,hq,gt,hmod⟩ := Nat.exists_prime_gt_modEq_one (max k 2) hm
    have cop := (hq.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hk.pos (lt_of_le_of_lt (le_max_left _ _) gt))).symm
    refine ⟨k*q,hk.mul (hq.odd_of_ne_two (by omega)),
      (Nat.squarefree_mul cop).mpr ⟨sq,hq.prime.squarefree⟩,
      by rw [length_mul_prime hk.pos hq,len],?_⟩
    intro d hd
    rcases split_divisor hq hd with old | ⟨e,he,rfl⟩
    · exact modk d old
    · simpa using hmod.mul (modk e he)

lemma avoid_small {k l : ℕ} (hl : l.Prime)
    (res : ∀ d : ℕ, d∣k → d ≡ 1 [MOD l]) :
    ∃ t : ℕ, ¬l∣t ∧ ∀ d e : ℕ, k=d*e → ¬l∣2*d+e*t ∧ ¬l∣2*d*t+e := by
  have pair (t d e : ℕ) (eq : k=d*e) :
      2*d+e*t ≡ 2*1+1*t [MOD l] ∧ 2*d*t+e ≡ 2*1*t+1 [MOD l] := by
    have hd := res d ⟨e,eq⟩
    have he := res e ⟨d,by rw [eq,Nat.mul_comm d e]⟩
    exact ⟨(hd.mul_left 2).add (he.mul_right t),((hd.mul_left 2).mul_right t).add he⟩
  by_cases three : l=3
  · subst l
    refine ⟨2,by decide,?_⟩
    intro d e eq
    obtain ⟨a,b⟩ := pair 2 d e eq
    exact ⟨fun h => (by decide : ¬3∣4) ((a.dvd_iff dvd_rfl).mp h),
      fun h => (by decide : ¬3∣5) ((b.dvd_iff dvd_rfl).mp h)⟩
  · have nd : ¬l∣3 := fun h => three (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h).resolve_left hl.ne_one)
    refine ⟨1,hl.not_dvd_one,?_⟩
    intro d e eq
    obtain ⟨a,b⟩ := pair 1 d e eq
    exact ⟨fun h => nd ((a.dvd_iff dvd_rfl).mp h),fun h => nd ((b.dvd_iff dvd_rfl).mp h)⟩

lemma extend_seed {k q : ℕ} (hk : 0<k) (hq : q.Prime)
    (h : ∀ d e : ℕ, k=d*e → (2*d+e*q).Prime ∧ (2*d*q+e).Prime)
    (d : ℕ) (hd : d∣k*q) : (2*d+(k*q)/d).Prime := by
  rcases split_divisor hq hd with old | ⟨e,he,rfl⟩
  · have dp := Nat.pos_of_dvd_of_pos old hk
    obtain ⟨e,eq⟩ := old
    have calcDiv : k*q/d=e*q := by rw [eq,Nat.mul_assoc,Nat.mul_div_cancel_left _ dp]
    rw [calcDiv]
    exact (h d e eq).1
  · have ep := Nat.pos_of_dvd_of_pos he hk
    obtain ⟨b,eq⟩ := he
    have calcDiv : k*q/(q*e)=b := by
      rw [show k*q=(q*e)*b by rw [eq]; ring,Nat.mul_div_cancel_left _ (Nat.mul_pos hq.pos ep)]
    rw [calcDiv,show 2*(q*e)=2*e*q by ring]
    exact (h e b eq).2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295124.main := by
  intro large global n _
  cases n with
  | zero =>
    refine ⟨1,by decide,by simp,?_⟩
    intro d hd
    rw [Nat.eq_one_of_dvd_one hd]
    decide
  | succ n =>
    let L := 2^(n+1)+1
    obtain ⟨k,odd,sq,len,res⟩ := seed L.factorial (Nat.factorial_ne_zero _) n
    obtain ⟨q,hq,_,all⟩ := global k odd sq (by
      intro l hl
      by_cases small : l ≤ L
      · exact avoid_small hl (fun d hd => (res d hd).of_dvd (Nat.dvd_factorial hl.pos small))
      · exact large k odd sq l hl (by simpa [L,len] using lt_of_not_ge small))
    exact ⟨k*q,Nat.mul_pos odd.pos hq.pos,by rw [length_mul_prime odd.pos hq,len],extend_seed odd.pos hq all⟩

end OMA.R_oeis_a295124_R1
