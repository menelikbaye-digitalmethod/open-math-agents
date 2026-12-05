import OMAStatements.S_oeis_a046932

/-! Filter the possible prime factors of the index of the actual period using shorter
repunits in base q. Each surviving prime needs one root witness in the field of degree
m * a(k) over GF(2), which can be far smaller than the degree of the long trinomial.
Different primes may use different roots. Credit: @drdedge. -/

namespace OMA.R_oeis_a046932_R2
open Polynomial OMA.S_oeis_a046932

/-- The short period divides s precisely when the long period divides the s-th q-repunit. -/
def H1 : Prop := ∀ k m : ℕ, 2 ≤ k → 1 ≤ m →
    let q := 2 ^ m
    let N := (q ^ k - 1) / (q - 1)
    0 < a k ∧ ∀ s : ℕ, a N ∣ (q ^ s - 1) / (q - 1) ↔ a k ∣ s

/-- For each prime whose removal preserves every prime-divisor test on the short
period r, find a nonzero vector in a Frobenius-linear kernel whose projective image still needs that prime power. -/
def H2 : Prop := ∀ k m : ℕ, 2 ≤ k → 1 ≤ m →
    let q := 2 ^ m
    let r := a k
    let D := (q ^ r - 1) / (q - 1)
    ∀ p : ℕ, p.Prime → p ∣ D →
      (∀ l : ℕ, l.Prime → l ∣ r → ¬ D / p ∣ (q ^ (r / l) - 1) / (q - 1)) →
      ∃ w : GaloisField 2 (m*r), w ≠ 0 ∧ w ^ (q^k) = w^q + w ∧
        (w ^ (q-1)) ^ (D / p) ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a046932.main := by
  intro h1 h2
  have full (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
      a ((2 ^ (k*m)-1)/(2^m-1)) = (2 ^ (a k*m)-1)/(2^m-1) := by
    let q := 2^m
    let r := a k
    let N := (q^k-1)/(q-1)
    let D := (q^r-1)/(q-1)
    have hq : 2 ≤ q := by simpa [q] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
    obtain ⟨hr,he⟩ := h1 k m hk hm
    change 0 < r at hr
    change ∀ s, a N ∣ (q ^ s - 1) / (q - 1) ↔ r ∣ s at he
    have hu : a N ∣ D := (he r).mpr dvd_rfl
    have hD : 0 < D := by
      apply Nat.div_pos _ (by omega)
      have hpow : q ≤ q^r := by simpa using Nat.pow_le_pow_right (by omega : 0 < q) hr
      omega
    have ha : a N ≠ 0 := by intro ha; simp only [ha,zero_dvd_iff] at hu; omega
    have hne : {j : ℕ | 0 < j ∧ (X^N + X + 1 : (ZMod 2)[X]) ∣ X^j+1}.Nonempty := by
      by_contra! h
      apply ha
      unfold a
      rw [h,Nat.sInf_empty]
    have hz := (Nat.sInf_mem hne).2
    change (X^N + X + 1 : (ZMod 2)[X]) ∣ X^(a N)+1 at hz
    have hfull : a N = D := by
      obtain ⟨c,hc⟩ := hu
      by_cases hc1 : c = 1
      · simpa only [hc1,mul_one] using hc.symm
      let p := c.minFac
      have hp : p.Prime := Nat.minFac_prime hc1
      obtain ⟨v,hv⟩ := Nat.minFac_dvd c
      have hdp : D = (a N*v)*p := by rw [hc,hv]; change a N*(p*v) = a N*v*p; ring
      have hpd : p ∣ D := by rw [hdp]; exact dvd_mul_left _ _
      have hdv : D/p = a N*v := by rw [hdp,Nat.mul_div_cancel _ hp.pos]
      have hposs (l : ℕ) (hl : l.Prime) (_ : l ∣ r) :
          ¬ D/p ∣ (q^(r/l)-1)/(q-1) := by
        intro h
        have hdiv : a N ∣ D/p := by rw [hdv]; exact dvd_mul_right _ _
        have hs := (he (r/l)).mp (hdiv.trans h)
        have hlt := Nat.div_lt_self hr hl.one_lt
        have hpos : 0 < r/l := Nat.div_pos (Nat.le_of_dvd hr ‹l ∣ r›) hl.pos
        exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hpos hs)
      obtain ⟨w,hw,hlin,ht'⟩ := h2 k m hk hm p hp hpd hposs
      let t := w^(q-1)
      have hpow : (q-1)*N+1 = q^k := by
        dsimp [N]
        rw [Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one q k)]
        exact Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by omega : 0 < q) k))
      have hpow' : q-1+1=q := by omega
      have htw : t ^ N * w = w ^ (q^k) := by
        dsimp [t]
        rw [← pow_mul, ← pow_succ, hpow]
      have htw' : t*w = w^q := by dsimp [t]; rw [← pow_succ,hpow']
      have ht : t^N+t+1=0 := by
        apply (mul_eq_zero.mp (show (t^N+t+1)*w = 0 from ?_)).resolve_right hw
        rw [add_mul,add_mul,htw,htw',one_mul,hlin]
        have hchar : (2 : GaloisField 2 (m*r))=0 := CharP.cast_eq_zero _ 2
        linear_combination (w^q+w)*hchar
      obtain ⟨s,hs⟩ := hz
      have hh := congrArg (aeval t) hs
      simp only [map_add,map_one,map_pow,aeval_X,map_mul,ht,zero_mul] at hh
      have hneg : -(1 : GaloisField 2 (m*r)) = 1 := by
        simpa only [map_neg,map_one] using congrArg (algebraMap (ZMod 2) (GaloisField 2 (m*r)))
          (show -(1 : ZMod 2) = 1 by decide)
      have hpw : t ^ a N = 1 := by simpa only [← eq_neg_iff_add_eq_zero,hneg] using hh
      exfalso
      apply ht'
      change t^(D/p)=1
      rw [hdv,pow_mul,hpw,one_pow]
    simpa only [N,D,q,r,← pow_mul,Nat.mul_comm m] using hfull
  exact ⟨fun k hk => by simpa using full k 1 hk (by decide),full⟩
end OMA.R_oeis_a046932_R2
