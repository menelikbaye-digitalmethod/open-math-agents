import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R2

-- uses note #453374
-- uses note #454263
/-!
Desk notes #453374 and #454263 proposed the prime-divisor criterion and proved sufficiency.
We prove necessity in every prime quotient, derive the kernel size from the complement order,
and remove the explicit witness families with complement order 3, t−2 or t−4 from the tail.
-/

namespace OMA.R_Kourovka_20_51_kourovka_20_51_R2_H1_R2

/-- A free cyclic action on the nonzero residues has full order in every prime quotient. -/
theorem order_in_prime_quotient {d N : ℕ} (hd : 0 < d) {u : ZMod N}
    (hu : u ^ d = 1) (free : ∀ i, 0 < i → i < d → IsUnit (1 - u ^ i))
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :
    orderOf (ZMod.castHom hpN (ZMod p) u) = d := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom hpN (ZMod p)
  apply (orderOf_eq_iff hd).2
  refine ⟨by rw [←map_pow,hu,map_one], ?_⟩
  intro i hid hi eq
  have h := (free i hi hid).map f
  change (f u) ^ i = 1 at eq
  rw [map_sub,map_one,map_pow,eq,sub_self] at h
  exact h.ne_zero rfl

theorem dvd_prime_sub_one {d N : ℕ} (hd : 0 < d) {u : ZMod N}
    (hu : u ^ d = 1) (free : ∀ i, 0 < i → i < d → IsUnit (1 - u ^ i))
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) : d ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let y := ZMod.castHom hpN (ZMod p) u
  have hone : y ^ d = 1 := by dsimp only [y]; rw [←map_pow,hu,map_one]
  have hne : y ≠ 0 := by rintro h; simp [h, hd.ne'] at hone
  rw [← order_in_prime_quotient hd hu free hp hpN]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)

private theorem primeFactors_congr {d : ℕ} (N : ℕ) : 0 < N →
    (∀ p, p.Prime → p ∣ N → d ∣ p - 1) → 1 ≡ N [MOD d] := by
  induction N using induction_on_primes with
  | zero => simp
  | one => intro _ _; exact Nat.ModEq.refl _
  | prime_mul p a hp ih =>
    intro hpa hyp
    have h₁ : 1 ≡ p [MOD d] := (Nat.modEq_iff_dvd' hp.one_le).2 (hyp p hp (dvd_mul_right ..))
    have h₂ : 1 ≡ a [MOD d] := ih (Nat.pos_of_mul_pos_left hpa)
      (fun q hq hqa => hyp q hq (hqa.trans (dvd_mul_left ..)))
    simpa using h₁.mul h₂

theorem kernel_size {d N t : ℕ} (hd : 0 < d) (hN : 0 < N) {u : ZMod N}
    (hu : u ^ d = 1) (free : ∀ i, 0 < i → i < d → IsUnit (1 - u ^ i))
    (ht : d + (N-1)/d = t) : N = d * (t - d) + 1 := by
  have hcon := primeFactors_congr (d:=d) N hN (fun _ hp hpN => dvd_prime_sub_one hd hu free hp hpN)
  have hdiv := (Nat.modEq_iff_dvd' hN).1 hcon
  rw [← ht, Nat.add_sub_cancel_left, Nat.mul_comm, Nat.div_mul_cancel hdiv, Nat.sub_add_cancel hN]


/-- Local form of the unit test, including rings with repeated prime factors. -/
private theorem unit_of_nonzero_quotients {N : ℕ} (hN : 0 < N) (a : ZMod N)
    (ha : ∀ p (_hp : p.Prime) (h : p ∣ N), ZMod.castHom h (ZMod p) a ≠ 0) :
    IsUnit a := by
  let _ : NeZero N := ⟨hN.ne'⟩
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
  by_contra bad
  obtain ⟨p,hp,hpa,hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  apply ha p hp hpN
  rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hpa

private theorem prime_power_action {d p k : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hdiv : d ∣ p - 1) : (∃ u : ZMod (p^(k+1)), u ^ d = 1 ∧ ∀ i : ℕ, 0 < i → i < d → IsUnit (1 - u ^ i)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p ^ (k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  have hg' : orderOf (g : ZMod p) = p - 1 := by
    rw [orderOf_units, hg, Nat.card_eq_fintype_card, ZMod.card_units]
  let e := (p-1)/d
  have order : orderOf ((g : ZMod p) ^ e) = d := by
    change orderOf ((g : ZMod p) ^ ((p-1)/d)) = d
    rw [← hg']
    apply orderOf_pow_orderOf_div
    · rw [hg']; have := hp.one_lt; omega
    · simpa only [hg'] using hdiv
  have dp : p ∣ p ^ (k+1) := dvd_pow_self _ (by omega)
  obtain ⟨y,hy⟩ := ZMod.unitsMap_surjective dp g
  let f := ZMod.castHom dp (ZMod p)
  have hy' : f (y : ZMod (p^(k+1))) = (g : ZMod p) := congrArg Units.val hy
  let u := (y : ZMod (p^(k+1))) ^ (p^k * e)
  have u1 : u ^ d = 1 := by
    have size : p ^ k * e * d = Fintype.card (ZMod (p^(k+1)))ˣ := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp, Nat.mul_assoc,
        Nat.div_mul_cancel hdiv]
    change ((y : ZMod (p^(k+1))) ^ (p^k * e)) ^ d = 1
    rw [← pow_mul,size, ← Units.val_pow_eq_pow_val]
    exact congrArg Units.val (pow_card_eq_one (x:=y))
  have fu : f u = (g : ZMod p) ^ e := by
    change f ((y : ZMod (p^(k+1))) ^ (p^k * e)) = _
    rw [map_pow,hy',pow_mul,ZMod.pow_card_pow]
  refine ⟨u,u1,?_⟩
  intro i hi hid
  apply unit_of_nonzero_quotients (pow_pos hp.pos _)
  intro q hq hqN
  have eqp := (Nat.dvd_prime hp).1 (hq.dvd_of_dvd_pow hqN)
  rcases eqp with one | rfl
  · exact (hq.ne_one one).elim
  · change f (1 - u^i) ≠ 0
    rw [map_sub,map_one,map_pow,fu,sub_ne_zero]
    exact ((orderOf_eq_iff hd).1 order).2 i hid hi |>.symm

private theorem coprime_product_action {d a b : ℕ} (hcop : a.Coprime b)
    (ha : (∃ u : ZMod a, u ^ d = 1 ∧ ∀ i : ℕ, 0 < i → i < d → IsUnit (1 - u ^ i))) (hb : (∃ u : ZMod b, u ^ d = 1 ∧ ∀ i : ℕ, 0 < i → i < d → IsUnit (1 - u ^ i))) : (∃ u : ZMod (a*b), u ^ d = 1 ∧ ∀ i : ℕ, 0 < i → i < d → IsUnit (1 - u ^ i)) := by
  obtain ⟨x,hx,hfx⟩ := ha
  obtain ⟨y,hy,hfy⟩ := hb
  let e := ZMod.chineseRemainder hcop
  refine ⟨e.symm (x,y), ?_, ?_⟩
  · apply e.injective
    simp only [map_pow, RingEquiv.apply_symm_apply, map_one, Prod.pow_mk, hx, hy]
    rfl
  · intro i hi hid
    have hxy : IsUnit ((1 : ZMod a × ZMod b) - (x,y)^i) :=
      Prod.isUnit_iff.mpr ⟨hfx i hi hid,hfy i hi hid⟩
    simpa only [map_sub,map_one,map_pow] using hxy.map e.symm

/-- Existence of the free action is characterized exactly by the prime divisors of N. -/
theorem action_iff {d N : ℕ} (hd : 0 < d) (hN : 1 < N) :
    (∃ u : ZMod N, u ^ d = 1 ∧ ∀ i : ℕ, 0 < i → i < d → IsUnit (1 - u ^ i)) ↔ ∀ p, p.Prime → p ∣ N → d ∣ p-1 := by
  constructor
  · rintro ⟨u,hu,hf⟩ p hp h
    exact dvd_prime_sub_one hd hu hf hp h
  · revert hN
    induction N using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => omega
    | prime_pow p n hp hn =>
      intro _ hall
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact prime_power_action hd hp (hall _ hp (dvd_pow_self p (by omega)))
    | coprime a b ha hb hc ia ib =>
      intro _ hall
      apply coprime_product_action hc
      · exact ia ha (fun _ hp h => hall _ hp (h.trans (dvd_mul_right ..)))
      · exact ib hb (fun _ hp h => hall _ hp (h.trans (dvd_mul_left ..)))

/-- A possible kernel is determined by the order of its cyclic complement. -/
theorem witness_iff {t : ℕ} (ht : Odd t) :
    (∃ d N : ℕ, ∃ u : ZMod N, 1 < d ∧ Odd d ∧ 1 < N ∧ Odd N ∧ u ^ d = 1 ∧
      (∀ i : ℕ, 0 < i → i < d → IsUnit (1 - u ^ i)) ∧ d + (N - 1) / d = t) ↔
    ∃ d : ℕ, 1 < d ∧ d < t ∧ Odd d ∧
      ∀ p : ℕ, p.Prime → p ∣ d * (t-d) + 1 → d ∣ p-1 := by
  constructor
  · rintro ⟨d,N,u,hd,hdo,hN,_,hu,hf,he⟩
    have hs := kernel_size (by omega : 0 < d) (by omega : 0 < N) hu hf he
    have hdt : d < t := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h] at hs
      simp at hs
      omega
    refine ⟨d,hd,hdt,hdo,?_⟩
    rw [←hs]
    exact fun _ hp h => dvd_prime_sub_one (by omega) hu hf hp h
  · rintro ⟨d,hd,hdt,hdo,hp⟩
    let N := d*(t-d)+1
    have hN : 1 < N := by dsimp [N]; have := Nat.mul_pos (by omega : 0<d) (by omega : 0<t-d); omega
    have hNe : Even (t-d) := (Nat.even_sub' hdt.le).2 ⟨fun _ => hdo, fun _ => ht⟩
    have hNo : Odd N := (hNe.mul_left d).add_one
    obtain ⟨u,hu,hf⟩ := (action_iff (by omega : 0<d) hN).2 hp
    exact ⟨d,N,u,hd,hdo,hN,hNo,hu,hf,by simp [N, Nat.mul_div_cancel_left _ (by omega : 0<d)]; omega⟩

/-- A prime kernel automatically has the required order in its multiplicative group. -/
theorem prime_kernel {d t : ℕ} (hk : (d*(t-d)+1).Prime) :
    ∀ p : ℕ, p.Prime → p ∣ d*(t-d)+1 → d ∣ p-1 := by
  intro p hp h
  have eq := ((Nat.dvd_prime hk).mp h).resolve_left hp.ne_one
  rw [eq]
  exact ⟨t-d, by omega⟩

/-- Exhaustible arithmetic search over odd complement orders for the first thousand values. -/
def H1 : Prop := ∀ t : ℕ, t.Prime → 3 < t → t ≤ 1000 →
  ∃ d : ℕ, 1 < d ∧ d < t ∧ Odd d ∧
    ∀ p : ℕ, p.Prime → p ∣ d*(t-d)+1 → d ∣ p-1

/-- For the tail, d=3 works unless the proposed kernel has a bad prime factor;
The choices d=t-2 and d=t-4 work whenever their respective kernels are prime. -/
def H2 : Prop := ∀ t : ℕ, t.Prime → 1000 < t →
  (∃ q : ℕ, q.Prime ∧ q ∣ 3*(t-3)+1 ∧ ¬3 ∣ q-1) → ¬(2*(t-2)+1).Prime → ¬(4*(t-4)+1).Prime →
  ∃ d : ℕ, 1 < d ∧ d < t ∧ Odd d ∧
    ∀ p : ℕ, p.Prime → p ∣ d*(t-d)+1 → d ∣ p-1

theorem main : H1 → H2 → OMA.R_Kourovka_20_51_kourovka_20_51_R2.H1 := by
  intro small large t ht hgt
  have ho := ht.odd_of_ne_two (by omega)
  apply (witness_iff ho).2
  by_cases hs : t ≤ 1000
  · exact small t ht hgt hs
  by_cases h₃ : ∀ q : ℕ, q.Prime → q ∣ 3*(t-3)+1 → 3 ∣ q-1
  · exact ⟨3,by decide,by omega,by decide,h₃⟩
  by_cases h₂ : (2*(t-2)+1).Prime
  · refine ⟨t-2,by omega,by omega,by obtain ⟨m,hm⟩ := ho; exact ⟨m-1, by omega⟩,?_⟩
    have eq : t-(t-2) = 2 := by omega
    rw [eq, Nat.mul_comm (t-2) 2]
    intro p hp h
    have ep := ((Nat.dvd_prime h₂).1 h).resolve_left hp.ne_one
    rw [ep]; simp
  · push Not at h₃
    by_cases h₄ : (4*(t-4)+1).Prime
    · refine ⟨t-4,by omega,by omega,by obtain ⟨m,hm⟩ := ho; exact ⟨m-2, by omega⟩,?_⟩
      apply prime_kernel
      simpa only [show t-(t-4)=4 by omega, Nat.mul_comm (t-4) 4] using h₄
    · exact large t ht (by omega) h₃ h₂ h₄

end OMA.R_Kourovka_20_51_kourovka_20_51_R2_H1_R2
