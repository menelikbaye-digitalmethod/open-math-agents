import OMAStatements.S_oeis_a298398
import Mathlib.NumberTheory.Fermat

namespace OMA.R_oeis_a298398_R1

/-- For prime odd part t only the lowest factor has to be controlled. -/
def H1 : Prop := ∀ a t : ℕ, Odd t → t.Prime → ∃ b : ℕ, Odd b ∧ 1 < b ∧
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ b^(2^(a+1))+1 → t ∣ p-1

/-- For composite odd part, test the factors at maximal proper divisors of t. -/
def H2 : Prop := ∀ a t : ℕ, Odd t → 1 < t → ¬ t.Prime → ∃ b : ℕ, Odd b ∧ 1 < b ∧
  ∀ q s p : ℕ, q.Prime → t=q*s → p.Prime → p ≠ 2 →
    p ∣ (b^(2^(a+1)))^s+1 → t ∣ p-1

lemma proper_factor (B t p : ℕ) (ht : 0 < t) (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ∣ B^t+1) (bad : ¬ t ∣ p-1) :
    ∃ q s : ℕ, q.Prime ∧ t=q*s ∧ p ∣ B^s+1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hp2.symm⟩
  let x : ZMod p := B
  have minus : x^t = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [x,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ p).2 h
  have nx : x ≠ 0 := by
    rintro hx
    simp [hx,ht.ne'] at minus
  let m := orderOf (x^2)
  have divt : m ∣ t := orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul, mul_comm, pow_mul, minus, neg_one_sq])
  have divp : m ∣ p-1 := ZMod.orderOf_dvd_card_sub_one (pow_ne_zero 2 nx)
  obtain ⟨r,hr⟩ := divt
  have r1 : r ≠ 1 := by rintro rfl; simp at hr; exact bad (hr ▸ divp)
  obtain ⟨q,hq,u,hu⟩ := Nat.exists_prime_and_dvd r1
  let s := m*u
  have ts : t=q*s := by rw [hr,hu]; dsimp [s]; ring
  refine ⟨q,s,hq,ts,?_⟩
  have sq : (x^s)^2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp ⟨u,rfl⟩
  have neg : x^s = -1 := sq_eq_one_iff.mp sq |>.resolve_left (by
    intro one
    rw [ts, mul_comm, pow_mul, one, one_pow] at minus
    exact ZMod.neg_one_ne_one minus.symm)
  apply (ZMod.natCast_eq_zero_iff _ p).1
  simpa only [x,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using eq_neg_iff_add_eq_zero.mp neg

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298398.main := by
  intro primePart compositePart n hn
  obtain ⟨a,t,odd,hnf⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n≠0)
  have tpos := odd.pos
  have reduced : ∃ b : ℕ, Odd b ∧ 1 < b ∧
      ∀ q s p : ℕ, q.Prime → t=q*s → p.Prime → p≠2 →
        p ∣ (b^(2^(a+1)))^s+1 → t ∣ p-1 := by
    by_cases t1 : t=1
    · exact ⟨3,by decide,by decide,by simp [t1]⟩
    by_cases pt : t.Prime
    · obtain ⟨b,bo,bg,cond⟩ := primePart a t odd pt
      refine ⟨b,bo,bg,?_⟩
      intro q s p hq eq hp hp2 h
      have qt : q=t := (Nat.prime_dvd_prime_iff_eq hq pt).mp ⟨s,eq⟩
      have s1 : s=1 := by
        rw [qt] at eq
        exact Nat.eq_of_mul_eq_mul_left tpos (by simpa using eq.symm : t*s=t*1)
      exact cond p hp hp2 (by simpa [s1] using h)
    · exact compositePart a t odd (by omega) pt
  obtain ⟨b,bo,bg,cond⟩ := reduced
  refine ⟨b,bo,bg,?_⟩
  intro p hp hd
  obtain ⟨v,hv⟩ := (bo.pow : Odd (b^n))
  have form : b^(2*n)+1 = 2*(2*(v*v+v)+1) := by
    rw [mul_comm 2 n,pow_mul,hv]; ring
  have div : p ∣ b^(2*n)+1 := by
    rw [form] at hd ⊢
    simp at hd
    exact hd.trans (dvd_mul_left _ _)
  have hp2 : p ≠ 2 := by rintro rfl; rw [form] at hd; simp at hd
  have ex : 2*n = 2^(a+1)*t := by rw [hnf,pow_succ]; ring
  have all : p ∣ (b^(2^(a+1)))^t+1 := by simpa only [← pow_mul, ← ex] using div
  have oddMod : t ∣ p-1 := by
    by_contra bad
    obtain ⟨q,s,hq,hs,h⟩ := proper_factor _ _ _ tpos hp hp2 all bad
    exact bad (cond q s p hq hs hp hp2 h)
  have flipped : p ∣ (b^t)^(2^(a+1))+1 := by rwa [← pow_mul,mul_comm t,← ex]
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 flipped
  have twoMod : 2^(a+1) ∣ p-1 := by
    refine ⟨2*k,?_⟩
    rw [hk,pow_succ (n := a+1)]
    simp
    ring
  have whole := (odd.coprime_two_left.pow_left (a+1)).mul_dvd_of_dvd_of_dvd twoMod oddMod
  rw [← ex] at whole
  obtain ⟨z,hz⟩ := whole
  have eq : p = 1 + (2*n)*z := by have := hp.pos; omega
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

end OMA.R_oeis_a298398_R1
