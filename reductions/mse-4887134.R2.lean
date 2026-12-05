import OMAStatements.S_mse_4887134

/-!
For N = 3 * 2^k + 1, a Fermat false positive would satisfy local
conditions on every prime power dividing N. The order of 2 modulo
p^a divides gcd(N-1,p-1), independently of a. Moreover the defining
equation of N forces the same lifting of Fermat's congruence for 3.
Thus repeated prime factors must simultaneously lift for both bases
to their full multiplicity. The squarefree case needs only prime fields.
Every perfect power is ruled out: for an odd exponent the geometric
sum is an odd divisor of 3 times a power of 2, and the square case
reduces to checking bases at most 7.
-/

namespace OMA.R_mse_4887134_R2

def H1 : Prop := ∀ k : ℕ, 1 ≤ k → Squarefree (3 * 2^k + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 3 * 2^k + 1 →
      2 ^ Nat.gcd (3 * 2^k) (p-1) ≡ 1 [MOD p]) →
    (3 * 2^k + 1).Prime

def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ¬ Squarefree (3 * 2^k + 1) →
    (∀ a b : ℕ, 1 < a → 1 < b → 3*2^k+1 ≠ a^b) →
    (∀ p : ℕ, p.Prime → p ∣ 3 * 2^k + 1 →
      2 ^ Nat.gcd (3 * 2^k) (p-1) ≡ 1 [MOD p]) →
    ∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ p^a ∣ 3 * 2^k + 1 ∧
      (¬ 2^(p-1) ≡ 1 [MOD p^a] ∨ ¬ 3^(p-1) ≡ 1 [MOD p^a])

lemma cast_power {b e m : ℕ} :
    b^e ≡ 1 [MOD m] ↔ (b : ZMod m)^e = 1 := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rfl

lemma local_order (k p t : ℕ) (hk : 1 ≤ k) (hp : p.Prime)
    (hdiv : p^(t+1) ∣ 3 * 2^k + 1)
    (h : 2^(3 * 2^k) ≡ 1 [MOD 3 * 2^k + 1]) :
    orderOf (2 : ZMod (p^(t+1))) ∣ Nat.gcd (3 * 2^k) (p-1) := by
  have pdiv : p ∣ 3 * 2^k + 1 := (dvd_pow_self p (by omega : t+1 ≠ 0)).trans hdiv
  have cop : (3 * 2^k).Coprime p := Nat.Coprime.of_dvd_right pdiv (by simp)
  have twoD : 2 ∣ 3 * 2^k :=
    (dvd_pow_self 2 (by omega : k ≠ 0)).trans (dvd_mul_left _ _)
  have cop2 : Nat.Coprime 2 p := Nat.Coprime.of_dvd_left twoD cop
  have hE := orderOf_dvd_iff_pow_eq_one.mpr (cast_power.mp (h.of_dvd hdiv))
  have ht := Nat.ModEq.pow_totient (cop2.pow_right (t+1))
  rw [Nat.totient_prime_pow_succ hp] at ht
  have hphi := orderOf_dvd_iff_pow_eq_one.mpr (cast_power.mp ht)
  have hC := (Nat.Coprime.of_dvd_left hE cop).pow_right t
  exact Nat.dvd_gcd hE (hC.dvd_of_dvd_mul_left hphi)

lemma both_bases (k p t : ℕ) (hk : 1 ≤ k) (hp : p.Prime)
    (hdiv : p^(t+1) ∣ 3 * 2^k + 1)
    (h : 2^(3 * 2^k) ≡ 1 [MOD 3 * 2^k + 1]) :
    2^(p-1) ≡ 1 [MOD p^(t+1)] ∧ 3^(p-1) ≡ 1 [MOD p^(t+1)] := by
  have ho := local_order k p t hk hp hdiv h
  have htwo := orderOf_dvd_iff_pow_eq_one.mp (ho.trans (Nat.gcd_dvd_right _ _))
  refine ⟨cast_power.mpr htwo, cast_power.mpr ?_⟩
  have pdiv : p ∣ 3 * 2^k + 1 := (dvd_pow_self p (by omega : t+1 ≠ 0)).trans hdiv
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hd := dvd_pow_self 2 (by omega : k ≠ 0)
    omega
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two hp2
  have hev : Even (p-1) := ⟨j, by omega⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at hz
  have hr : (3 : ZMod (p^(t+1))) * 2^k = -1 := by linear_combination hz
  have hh := congrArg (fun x : ZMod (p^(t+1)) => x^(p-1)) hr
  simpa only [Nat.cast_ofNat, mul_pow, ← pow_mul, Nat.mul_comm k (p-1), pow_mul (2 : ZMod (p^(t+1))) (p-1) k,
    htwo, one_pow, mul_one, hev.neg_one_pow] using hh

lemma odd_factor_small (k d : ℕ) (h : Odd d) (hd : d ∣ 3*2^k) : d ∣ 3 :=
  (h.coprime_two_right.pow_right k).dvd_of_dvd_mul_right hd

lemma square_bound (k u : ℕ) (hk : 1 ≤ k) (he : u^2 = 3*2^k+1) : u ≤ 7 := by
  have d2 : 2 ∣ 3*2^k := (dvd_pow_self 2 (by omega : k ≠ 0)).trans (dvd_mul_left _ _)
  have hu : Odd u := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (by rw [he]; exact Nat.odd_iff.mpr (by omega))
  have up : 1 ≤ u := by by_contra! h; interval_cases u; simp_all
  have hprod : (u-1)*(u+1)=3*2^k := by
    have add : u-1+1=u := by omega
    nlinarith only [he, congrArg (fun x : ℕ => x*(u+1)) add]
  let d := if u%4=1 then (u+1)/2 else (u-1)/2
  have ud := Nat.odd_iff.mp hu
  have dodd : Odd d := by dsimp [d]; split <;> exact Nat.odd_iff.mpr (by omega)
  have dv : d ∣ 3*2^k := by
    rw [← hprod]
    dsimp [d]
    split
    · apply Dvd.dvd.trans (b := u+1) _ (dvd_mul_left _ _)
      exact ⟨2, by omega⟩
    · apply Dvd.dvd.trans (b := u-1) _ (dvd_mul_right _ _)
      exact ⟨2, by omega⟩
  have dle := Nat.le_of_dvd (by decide : 0 < 3) (odd_factor_small k d dodd dv)
  dsimp [d] at dle
  split at dle <;> omega

lemma no_perfect_power (k a b : ℕ) (hk : 1 ≤ k) (ha : 1 < a) (hb : 1 < b)
    (h : 2^(3*2^k) ≡ 1 [MOD 3*2^k+1]) : 3*2^k+1 ≠ a^b := by
  intro eqn
  rcases Nat.even_or_odd b with ev | od
  · obtain ⟨j,hj⟩ := ev
    have he : (a^j)^2 = 3*2^k+1 := by rw [← pow_mul, show j*2=b by omega, ← eqn]
    have ub := square_bound k (a^j) hk he
    have sb := Nat.pow_le_pow_left ub 2
    have small : k ≤ 4 := by
      by_contra! large
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ k by omega)
      norm_num at this sb
      omega
    generalize a^j = u at he ub
    interval_cases k <;> interval_cases u <;> norm_num [Nat.ModEq] at *
  · let S := ∑ i ∈ Finset.range b, a^i
    have E : S*(a-1)=3*2^k := by
      rw [geom_sum_mul_of_one_le (by omega : 1 ≤ a) b, ← eqn]; omega
    have dv : S ∣ 3*2^k := ⟨a-1,E.symm⟩
    have d2 : 2 ∣ 3*2^k := (dvd_pow_self 2 (by omega : k ≠ 0)).trans (dvd_mul_left _ _)
    have ao : Odd a := (Nat.odd_pow_iff (by omega : b ≠ 0)).mp (by rw [← eqn]; exact Nat.odd_iff.mpr (by omega))
    have so : Odd S := by
      have hr : (S : ZMod 2) = 1 := by
        have ca : (a : ZMod 2) = 1 := by
          obtain ⟨v,hv⟩ := ao
          rw [hv]; push_cast; simp [show (2 : ZMod 2)=0 by decide]
        obtain ⟨v,hv⟩ := od
        dsimp [S]; push_cast
        simp [ca,hv,show (2 : ZMod 2)=0 by decide]
      have z := (ZMod.natCast_eq_natCast_iff S 1 2).mp (by simpa using hr)
      exact Nat.odd_iff.mpr z
    have sl := Nat.le_of_dvd (by decide : 0 < 3) (odd_factor_small k S so dv)
    have b3 : 3 ≤ b := by obtain ⟨v,hv⟩ := od; omega
    have lb : (∑ i ∈ Finset.range 3, a^i) ≤ S :=
      Finset.sum_le_sum_of_subset (Finset.range_mono b3)
    simp [Finset.sum_range_succ] at lb
    nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_mse_4887134.main := by
  intro hs hl k hk
  constructor
  · intro hp
    have cop : Nat.Coprime 2 (3*2^k+1) := by
      apply Nat.Coprime.of_dvd_left (b := 3*2^k+1) (a₂ := 3*2^k)
      · exact (dvd_pow_self 2 (by omega : k ≠ 0)).trans (dvd_mul_left _ _)
      · simp
    simpa [Nat.totient_prime hp] using Nat.ModEq.pow_totient cop
  · intro h
    have fieldTest (p : ℕ) (hp : p.Prime) (hd : p ∣ 3*2^k+1) :
        2^Nat.gcd (3*2^k) (p-1) ≡ 1 [MOD p] := by
      have := local_order k p 0 hk hp (by simpa using hd) h
      have hdigit : 2 ^ Nat.gcd (3*2^k) (p-1) ≡ 1 [MOD p^(0+1)] := by
        apply cast_power.mpr
        push_cast
        exact orderOf_dvd_iff_pow_eq_one.mp this
      simpa using hdigit
    by_cases sf : Squarefree (3*2^k+1)
    · exact hs k hk sf fieldTest
    · obtain ⟨p,a,hp,ha,hd,fail⟩ := hl k hk sf (fun a b ha hb => no_perfect_power k a b hk ha hb h) fieldTest
      cases a with
      | zero => omega
      | succ t =>
        have both := both_bases k p t hk hp hd h
        exact (fail.elim (fun hn => hn both.1) (fun hn => hn both.2)).elim

end OMA.R_mse_4887134_R2
