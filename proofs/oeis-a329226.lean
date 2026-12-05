import OMAStatements.S_oeis_a329226

-- Credit: @npnelson for the A329226 construction; @sebastianbachmaier for the credited helpers below.

/-! A cyclotomic proof for the exponent-plus-one divisibility conjecture A329226.
The generic valuation, factor-count, and cyclotomic norm lemmas below are by
@sebastianbachmaier in the Erdős 977 proof, upstream commit
https://github.com/lefttosolve2/open-math-agents/blob/a9f5413c23e85b434e880f237d5d7141d302729b/proofs/Erdos977.erdos_977.variants.schinzel.lean .
Here they are applied at negative squares, where the norm bound needs no exceptions. -/
namespace OMA.A329226
open Polynomial
lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  have := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  have : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ N ≤ p ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by
    intro d hd hdN
    obtain ⟨hdn, hdmax, _⟩ := h d hd hdN
    exact le_antisymm (hqmax _ hd hdn) (hdmax _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  refine ⟨q, hq, hqn, ?_⟩
  calc N = q ^ N.factorization q := hNe.trans (congrArg (q ^ ·) hf.symm)
       _ ≤ _ := Nat.pow_le_pow_right hq.pos hqe

lemma norm_cyclotomic_ge (m : ℕ) (hm : 0 < m) (Y : ℂ) (hY : 1 ≤ ‖Y‖) :
    (‖Y‖ - 1) ^ Nat.totient m ≤ ‖eval Y (cyclotomic m ℂ)‖ := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => sub_nonneg.2 hY)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y‖ - 1 = ‖Y‖ - ‖μ‖ := by rw [hμ.norm'_eq_one hm.ne']
    _ ≤ ‖Y - μ‖ := norm_sub_norm_le _ _

private theorem odd_order_prime {d : ℕ} (hd : 1 < d) (ho : Odd d)
    (z : ℤ) (hz : 4 ≤ |z|) : ∃ q : ℕ, q.Prime ∧ orderOf (z : ZMod q) = d := by
  let N := ((cyclotomic d ℤ).eval z).natAbs
  have grow (t : ℕ) : t+1 ≤ 3^t := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ]; omega
  have big (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) : p < 3^d.totient := by
    have hφ := Nat.totient_dvd_of_dvd hpd
    rw [Nat.totient_prime hp] at hφ
    have hpφ := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : d > 0)) hφ
    have hpp := hp.two_le
    have a := grow (p-2)
    have b : p-1 = (p-2)+1 := by omega
    calc p < 3^(p-1) := by rw [b,pow_succ]; omega
         _ ≤ _ := Nat.pow_le_pow_right (by decide) hpφ
  have hn : (3:ℝ)^d.totient ≤ N := by
    have he := cyclotomic.eval_apply z d (Int.castRingHom ℂ)
    simp only [eq_intCast] at he
    have hb := norm_cyclotomic_ge d (by omega) (z:ℂ)
    rw [he, Complex.norm_intCast, Complex.norm_intCast] at hb
    dsimp [N]
    rw [Nat.cast_natAbs, Int.cast_abs]
    have hz' : (4 : ℝ) ≤ |(z:ℝ)| := by exact_mod_cast hz
    exact (pow_le_pow_left₀ (by norm_num) (by linarith) _).trans (hb (by linarith))
  have hN' : 3^d.totient ≤ N := by exact_mod_cast hn
  have hN : 1 < N := by
    have hpos := Nat.totient_pos.mpr (by omega : d > 0)
    have := grow d.totient
    omega
  by_contra! hbad
  suffices ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ N ≤ p^1 by
    obtain ⟨p,hp,hpd,h⟩ := this
    have := big p hp hpd
    simp [pow_one] at h
    omega
  apply le_of_prime_factors N d 1 hN
  intro q hq hqN
  have := Fact.mk hq
  have hqz : (q:ℤ) ∣ eval z (cyclotomic d ℤ) := Int.natCast_dvd.mpr hqN
  have hqd : q ∣ d := by
    by_contra h
    have : NeZero (d : ZMod q) := ⟨by rwa [ne_eq, ZMod.natCast_eq_zero_iff]⟩
    have hr : IsRoot (cyclotomic d (ZMod q)) (z : ZMod q) := by
      rw [IsRoot.def]
      have he := cyclotomic.eval_apply z d (Int.castRingHom (ZMod q))
      simp only [eq_intCast] at he
      rw [he, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hqz
    exact hbad q hq ((isRoot_cyclotomic_iff.mp hr).eq_orderOf.symm)
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hqd)
  obtain ⟨hm, hsq⟩ := P_lemma z (by omega) d q (by omega) hq hq2 hqd hqz
  refine ⟨hqd, hm, ?_⟩
  by_contra! hf
  have hs : q^2 ∣ N := (hq.pow_dvd_iff_le_factorization (by omega)).mpr hf
  exact hsq (Int.natCast_dvd.mpr (by exact_mod_cast hs))

private theorem seed_prime {k : ℕ} (hk : 1 < k) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ k^2+1 := by
  let N := k^2+1
  have hs : 2 < N := by dsimp [N]; nlinarith
  have hfour : ¬4 ∣ N := by
    have hmod := Nat.mod_lt k (by decide : 0 < 4)
    change ¬4 ∣ k^2+1
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod]
    interval_cases k % 4 <;> decide
  by_contra! h
  have hall {q : ℕ} (hq : q.Prime) (hd : q ∣ N) : q=2 := by
    by_contra hn
    exact h q hq hn hd
  have e := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : N ≠ 0) hall
  have ht : 2 ≤ N.primeFactorsList.length := by
    by_contra! hn
    interval_cases N.primeFactorsList.length <;> simp_all
  apply hfour
  rw [e]
  exact pow_dvd_pow 2 ht

private theorem supplier {k d : ℕ} (hk : 1 < k) (ho : Odd d) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ d ∣ q-1 ∧ q ∣ k^(2*d)+1 := by
  by_cases hd : d=1
  · subst d
    obtain ⟨q,hq,h2,h⟩ := seed_prime hk
    exact ⟨q,hq,h2,one_dvd _,by simpa using h⟩
  have hd' : 1 < d := by have := ho.pos; omega
  let z := -(k:ℤ)^2
  have hz : 4 ≤ |z| := by
    dsimp [z]
    rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hk' : (2:ℤ) ≤ k := by exact_mod_cast hk
    nlinarith
  obtain ⟨q,hq,horder⟩ := odd_order_prime hd' ho z hz
  have : Fact q.Prime := ⟨hq⟩
  have hpow := pow_orderOf_eq_one (z:ZMod q)
  rw [horder] at hpow
  have hnz : (z:ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : d ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hdiv := ZMod.orderOf_dvd_card_sub_one hnz
  rw [horder] at hdiv
  have hq' := hq.two_le
  have := Nat.le_of_dvd (by omega : 0 < q-1) hdiv
  refine ⟨q,hq,by omega,hdiv, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  change ((-(k:ℤ)^2 : ℤ):ZMod q)^d = 1 at hpow
  push_cast at hpow ⊢
  rw [ho.neg_pow] at hpow
  rw [pow_mul]
  linear_combination -hpow

private theorem larger {k m : ℕ} (hk : 1 < k) (hm : m%4=1) (h : m ∣ k^(m+1)+1) :
    ∃ n : ℕ, m < n ∧ n%4=1 ∧ n ∣ k^(n+1)+1 := by
  let d := (m+1)/2
  have hd : 2*d = m+1 := by dsimp [d]; omega
  have ho : Odd d := ⟨m/4, by dsimp [d]; omega⟩
  obtain ⟨q,hq,hq2,hdiv,hseed⟩ := supplier hk ho
  have : Fact q.Prime := ⟨hq⟩
  have hpow := (ZMod.natCast_eq_zero_iff _ _).mpr hseed
  push_cast at hpow
  have hs : ((k:ZMod q)^d)^2 = -1 := by
    rw [←pow_mul,mul_comm d]
    exact eq_neg_of_add_eq_zero_left hpow
  have hn3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs
  have hodd := hq.odd_of_ne_two hq2
  have h1 : q%4=1 := by obtain ⟨j,hj⟩ := hodd; omega
  have hcop : Nat.Coprime 4 d := (Nat.coprime_two_left.mpr ho).pow_left 2
  have h4 : 4 ∣ q-1 := by omega
  have hfull := hcop.mul_dvd_of_dvd_of_dvd h4 hdiv
  have hqp := hq.two_le
  have hlt := Nat.le_of_dvd (by omega : 0<q-1) hfull
  obtain ⟨v,hv⟩ := hfull
  have hqv : q=1+(2*(m+1))*v := by rw [←hd]; nlinarith only [hv, hqp, Nat.sub_add_cancel (by omega : 1≤q)]
  have hfac : k^(m+1)+1 ∣ k^(m*q+1)+1 := by
    have he : m*q+1 = (m+1)*(2*(m*v)+1) := by rw [hqv]; ring
    rw [he,pow_mul]
    have odd : Odd (2*(m*v)+1) := ⟨_,rfl⟩
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (k^(m+1)) 1
  have hqm : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr (fun he => by
    have := Nat.le_of_dvd (by omega : 0 < m) he
    omega)).symm
  refine ⟨m*q, ?_, ?_, hqm.mul_dvd_of_dvd_of_dvd (h.trans hfac) ?_⟩
  · exact lt_mul_right (by omega) hq.one_lt
  · rw [Nat.mul_mod, hm, h1]
  · rw [hd] at hseed
    exact hseed.trans hfac

theorem solutions (k : ℕ) (hk : 1 < k) :
    {m : ℕ | 0 < m ∧ m ∣ k^(m+1)+1}.Infinite := by
  have unbounded (b : ℕ) : ∃ m : ℕ, b < m ∧ m%4=1 ∧ m ∣ k^(m+1)+1 := by
    induction b with
    | zero => exact ⟨1,by decide,by decide,one_dvd _⟩
    | succ b ih =>
      obtain ⟨m,hm,hr,hd⟩ := ih
      obtain ⟨n,hn,hnr,hnd⟩ := larger hk hr hd
      exact ⟨n,by omega,hnr,hnd⟩
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨m,h,_,hd⟩ := unbounded b
  exact ⟨m,⟨by omega,hd⟩,h⟩

end OMA.A329226

theorem OMA.solution : type_of% @OMA.S_oeis_a329226.main := OMA.A329226.solutions
