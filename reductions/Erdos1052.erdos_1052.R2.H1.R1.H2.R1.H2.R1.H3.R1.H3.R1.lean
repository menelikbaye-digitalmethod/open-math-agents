import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R1

/-!
# How a mixed donor receives its prime factor

Credit: @ryouiki. For a simple prime p, let k be the exponent of the fixed repeated
prime q in p+1 and let e be its exponent in n. If q supplies p directly, then
3k<e. If the supply comes from q through a chain of simple primes, every simple
child r dividing p+1 has r<q^(e−2k), and 2k<e when k is positive. For q equal
to 3, 5 or 7, the next exponent 2k+1 is impossible as well.

The other possible origin is the binary component or a different repeated prime.
In that case an actual chain gives positive coefficients C<D≤2C for which
s^v_s(n)+D=C(p+1). The three residuals ask for uniform bounds in these cases.

The sixfold size bound and pointwise valuation cap are from the parent reduction
by @ChristFollower873461 (#53787). See @strantalis (#60259) for affine accounting
along ascending suppliers with different endpoint residues, and #56360 for
quadratic reciprocity restrictions on direct suppliers.
-/

namespace OMA.IncomingSupplier

open OMA.R_Erdos1052_erdos_1052_R2

/-- Each odd prime of exponent one receives its factor from exactly one prime-power component. -/
theorem exists_unique {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hodd : p ≠ 2) (hone : n.factorization p = 1) :
    ∃! s : ℕ, s ∈ n.primeFactors ∧ p ∣ s ^ n.factorization s + 1 := by
  classical
  obtain ⟨hnpos, hbal⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hbal
  have hpp := Nat.prime_of_mem_primeFactors hp
  let f := fun s : ℕ => 1 + s ^ n.factorization s
  have hprod : (∏ s ∈ n.primeFactors, f s) = 2 * n := hbal
  have hdiv : p ∣ ∏ s ∈ n.primeFactors, f s := by
    rw [hprod]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
  obtain ⟨s, hs, hps⟩ := (hpp.prime.dvd_finsetProd_iff f).mp hdiv
  refine ⟨s, ⟨hs, by simpa [f, Nat.add_comm] using hps⟩, ?_⟩
  rintro t ⟨ht, hpt⟩
  by_contra hne
  have hsub : ({t,s} : Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset_iff.mpr ⟨ht, Finset.singleton_subset_iff.mpr hs⟩
  have hp2prod : p ^ 2 ∣ 2 * n := by
    rw [← hprod, sq]
    have hpair := Finset.prod_dvd_prod_of_subset ({t,s} : Finset ℕ) n.primeFactors f hsub
    rw [Finset.prod_pair hne] at hpair
    apply dvd_trans _ hpair
    apply mul_dvd_mul _ hps
    simpa [f, Nat.add_comm] using hpt
  have hv := (hpp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : (2:ℕ) ≠ 0)
    hnpos.ne')).mp hp2prod
  rw [Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg hodd.symm, zero_add, hone] at hv
  omega

/-- An odd simple supplier has shift at least twice the supplied odd prime. -/
theorem simple_growth {n p s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : s.Prime) (hs2 : s ≠ 2) (hs1 : n.factorization s = 1)
    (hdiv : p ∣ s ^ n.factorization s + 1) : 2 * p ≤ s + 1 := by
  rw [hs1, pow_one] at hdiv
  have hsmod := hs.eq_two_or_odd.resolve_left hs2
  have h2 : 2 ∣ s + 1 := by omega
  have hcop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.dvd_prime hp).mp h |>.resolve_left (by decide)).symm
  exact Nat.le_of_dvd (Nat.succ_pos _) (hcop.mul_dvd_of_dvd_of_dvd h2 hdiv)

end OMA.IncomingSupplier

namespace OMA.DonorOrigin

/-- An odd prime dividing the successor of an odd prime power has cofactor at least two. -/
theorem power_cofactor {s z e : ℕ} (hs : s.Prime) (hs2 : s ≠ 2)
    (hz : z.Prime) (hz2 : z ≠ 2) (hd : z ∣ s^e + 1) :
    ∃ c : ℕ, 2 ≤ c ∧ s^e + 1 = c * z := by
  obtain ⟨c, hc⟩ := hd
  have os : s^e % 2 = 1 := Nat.odd_iff.mp (hs.odd_of_ne_two hs2).pow
  have oz := Nat.odd_iff.mp (hz.odd_of_ne_two hz2)
  refine ⟨c, ?_, hc.trans (Nat.mul_comm ..)⟩
  by_contra! small
  have zeroOrOne : c = 0 ∨ c = 1 := by omega
  rcases zeroOrOne with rfl | rfl <;> simp only [Nat.mul_zero, Nat.mul_one] at hc <;> omega

/-- The origin is the binary component or an odd component of exponent greater
than one. Every subsequent edge joins two actual odd prime factors of exponent
one, with the supplied prime dividing the supplier's successor. -/
theorem origin {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    p ∈ S → ∃ s ∈ n.primeFactors, (s = 2 ∨ n.factorization s ≠ 1) ∧
      ∃ z ∈ S, z ∣ s^n.factorization s + 1 ∧
        Relation.ReflTransGen (fun u v : ℕ =>
          u ∈ S ∧ v ∈ S ∧ v ∣ u+1 ∧ ∃ c : ℕ, 2 ≤ c ∧ u+1 = c*v) z p := by
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
  let R := fun u v : ℕ => u ∈ S ∧ v ∈ S ∧ v ∣ u+1 ∧ ∃ c : ℕ, 2 ≤ c ∧ u+1 = c*v
  let G := fun v : ℕ => ∃ s ∈ n.primeFactors, (s = 2 ∨ n.factorization s ≠ 1) ∧
    ∃ z ∈ S, z ∣ s^n.factorization s+1 ∧ Relation.ReflTransGen R z v
  change p ∈ S → G p
  intro hp
  have climb (k : ℕ) : ∀ v ∈ S, n-v = k → G v := by
    induction k using Nat.strong_induction_on with
    | h k earlier =>
      intro v hv hk
      obtain ⟨hvpf, v2, v1⟩ := Finset.mem_filter.mp hv
      have vp := Nat.prime_of_mem_primeFactors hvpf
      obtain ⟨s, ⟨hs, supplies⟩, _⟩ := OMA.IncomingSupplier.exists_unique hn hvpf v2 v1
      by_cases terminal : s = 2 ∨ n.factorization s ≠ 1
      · exact ⟨s, hs, terminal, v, hv, supplies, .refl⟩
      have s2 : s ≠ 2 := fun e => terminal (Or.inl e)
      have s1 : n.factorization s = 1 := by
        by_contra ne
        exact terminal (Or.inr ne)
      have hsS : s ∈ S := Finset.mem_filter.mpr ⟨hs, s2, s1⟩
      have sp := Nat.prime_of_mem_primeFactors hs
      have growth := OMA.IncomingSupplier.simple_growth vp v2 sp s2 s1 supplies
      have sn := Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hs)
      have shorter : n-s < k := by have := vp.two_le; omega
      obtain ⟨root, hroot, choice, z, hz, initial, path⟩ := earlier (n-s) shorter s hsS rfl
      have factor := power_cofactor sp s2 vp v2 supplies
      rw [s1, pow_one] at supplies factor
      exact ⟨root, hroot, choice, z, hz, initial, path.tail ⟨hsS, hv, supplies, factor⟩⟩
  exact climb (n-p) p hp rfl

/-- Forget the labels and divisibility certificates on the edges of a genuine path. -/
theorem numeric_chain {S : Finset ℕ} {z p : ℕ}
    (h : Relation.ReflTransGen (fun u v : ℕ =>
      u ∈ S ∧ v ∈ S ∧ v ∣ u+1 ∧ ∃ c : ℕ, 2 ≤ c ∧ u+1 = c*v) z p) :
    Relation.ReflTransGen (fun u v : ℕ => ∃ c : ℕ, 2 ≤ c ∧ u+1 = c*v) z p := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail edge.2.2.2

/-- The odd root power supplies the first edge of the numerical chain. -/
theorem power_chain {n s z p : ℕ} (hs : s ∈ n.primeFactors) (hs2 : s ≠ 2)
    (hz : z ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1))
    (hd : z ∣ s^n.factorization s + 1)
    (path : Relation.ReflTransGen (fun u v : ℕ => ∃ c : ℕ, 2 ≤ c ∧ u+1 = c*v) z p) :
    Relation.ReflTransGen (fun u v : ℕ => ∃ c : ℕ, 2 ≤ c ∧ u+1 = c*v) (s^n.factorization s) p :=
  Relation.ReflTransGen.head (power_cofactor (Nat.prime_of_mem_primeFactors hs) hs2
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hz).1) (Finset.mem_filter.mp hz).2.1 hd) path

end OMA.DonorOrigin

namespace OMA.MixedDonorDivisibility

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1 (two_mul_child_mul_core_dvd_shift)

/-- The repeated-prime valuation of a simple donor shift is bounded by that in the number.
A simple child and the full repeated prime power divide the odd part of the shift together. -/
theorem mixed_child_data {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1))
    (hq : q ∈ n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s ≠ 1))
    (hr : r ∈ n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1))
    (hdr : r ∣ p+1) :
    (p+1).factorization q ≤ n.factorization q ∧
    2*r*q^((p+1).factorization q) ∣ p+1 ∧
    6*q^((p+1).factorization q) ≤ p+1 := by
  classical
  have hd : 2*r*q^((p+1).factorization q) ∣ p+1 := by
    refine dvd_trans (Nat.mul_dvd_mul_left (2*r) ?_) (two_mul_child_mul_core_dvd_shift hp hr hdr)
    exact Finset.dvd_prod_of_mem (fun s => s^((p+1).factorization s)) hq
  have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
  have hr2 := (Finset.mem_filter.mp hr).2.1
  have hr3 : 3 ≤ r := by have := hrp.two_le; omega
  refine ⟨?_, hd, (Nat.mul_le_mul_right _ (show 6 ≤ 2*r by omega)).trans
    (Nat.le_of_dvd (Nat.succ_pos p) hd)⟩
  obtain ⟨hnpos, heq⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at heq
  obtain ⟨hpf, _, hp1⟩ := Finset.mem_filter.mp hp
  have hshift : p+1 ∣ 2*n := by
    rw [← heq, show p+1 = 1 + p^n.factorization p by rw [hp1, pow_one, add_comm]]
    exact Finset.dvd_prod_of_mem _ hpf
  have hm := (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero p)
    (mul_ne_zero (by decide) hnpos.ne')).mpr hshift q
  have hq2 := (Finset.mem_filter.mp hq).2.1
  simpa [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hnpos.ne',
    Nat.prime_two.factorization, Finsupp.single_apply, Ne.symm hq2] using hm

end OMA.MixedDonorDivisibility

namespace OMA.DirectDonorThree

private theorem complement {Q p t : ℕ} (hdiv : Q ∣ p+1) (hone : p*t ≡ 1 [MOD Q]) :
    Q ∣ t+1 := by
  have hzero := hdiv.modEq_zero_nat.mul_right t
  rw [Nat.add_mul, one_mul, zero_mul] at hzero
  rw [Nat.add_comm t]
  exact Nat.modEq_zero_iff_dvd.mp ((hone.add_right t).symm.trans hzero)

/-- The repeated component supplying a mixed donor has exponent strictly
greater than three times the valuation returned by that donor. -/
theorem bound {p q k e : ℕ} (hp : p.Prime) (hq : 3 ≤ q) (hk : 0 < k) (hke : k ≤ e)
    (hdiv : q^k ∣ p+1) (hsize : 6*q^k ≤ p+1) (hback : p ∣ q^e+1) : 3*k < e := by
  let Q := q^k
  have hQ : 3 ≤ Q := hq.trans (by simpa [Q] using Nat.pow_le_pow_right (by omega : 0<q) (show 1 ≤ k by omega))
  change Q ∣ p+1 at hdiv
  change 6*Q ≤ p+1 at hsize
  obtain ⟨t, ht⟩ := hback
  have hqe : Q ∣ q^e := pow_dvd_pow q hke
  have htdiv : Q ∣ t+1 := by
    apply complement hdiv
    rw [←ht]
    simpa only [zero_add] using hqe.modEq_zero_nat.add_right 1
  have htle := Nat.le_of_dvd (by omega : 0<t+1) htdiv
  have htwo : 2*k < e := by
    by_contra! bad
    have high : q^e ≤ Q^2 := by
      have cmp := Nat.pow_le_pow_right (by omega : 0<q) bad
      simpa only [Q, Nat.mul_comm 2 k, pow_mul] using cmp
    have low := Nat.mul_le_mul (show 3*Q ≤ p by omega) (show Q ≤ 2*t by omega)
    nlinarith only [low, high, ht, show 9 ≤ Q*Q from Nat.mul_le_mul hQ hQ]
  obtain ⟨x, hx⟩ := hdiv
  obtain ⟨y, hy⟩ := htdiv
  have hx6 : 6 ≤ x := by
    exact Nat.le_of_mul_le_mul_left (show Q*6 ≤ Q*x by omega) (by omega)
  have hy1 : 1 ≤ y := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero (by omega : y≤0), Nat.mul_zero] at hy
    omega
  have hid : q^e + Q*(x+y) = Q^2*(x*y) := by
    have eq : q^e + (p+1)+(t+1) = (p+1)*(t+1) := by nlinarith only [ht]
    rw [hx,hy] at eq
    nlinarith only [eq]
  have div2 : Q*Q ∣ q^e := by
    simpa only [Q, ←pow_add, ←two_mul] using (pow_dvd_pow q htwo.le)
  have dsum : Q ∣ x+y := by
    apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0<Q)
    apply (Nat.dvd_add_iff_right div2).mpr
    rw [hid, pow_two]
    exact dvd_mul_right _ _
  have sumlarge := Nat.le_of_dvd (by omega : 0 < x+y) dsum
  have hxy : x+y ≤ x*y+1 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y≠0)
    simp only [Nat.succ_eq_add_one]
    nlinarith only [Nat.zero_le (u*v)]
  have hcube : Q^3 < 3*q^e := by
    by_cases small : Q=3
    · rw [small] at hid ⊢
      nlinarith only [hx6,hy1,hid,hxy]
    · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le' sumlarge
      have hstep := Nat.mul_le_mul_left (Q^2) hxy
      have hQQ : Q ≤ Q^2 := by simpa only [pow_two, mul_one] using Nat.mul_le_mul_left Q (show 1≤Q by omega)
      have htail := Nat.mul_le_mul_right v hQQ
      have hfour := Nat.mul_le_mul_right (Q^2) (show 4≤Q by omega)
      have hpos : 0<Q^2 := by positivity
      rw [hv] at hid hstep
      nlinarith only [hid,hstep,htail,hfour,hpos]
  have hthree : 3*k ≤ e := by
    by_contra! bad
    have hle := Nat.pow_le_pow_right (by omega : 0<q) (show e+1 ≤ 3*k by omega)
    have scaled := Nat.mul_le_mul_right (q^e) hq
    rw [pow_succ, Nat.mul_comm 3 k, pow_mul] at hle
    change q^e*q ≤ Q^3 at hle
    nlinarith only [scaled, hle, hcube]
  by_contra! bad
  have ee : e = k*3 := by omega
  let F := Q^2-Q+1
  have hF : F+Q = Q^2+1 := by
    dsimp [F]
    have : Q ≤ Q^2 := by simpa only [pow_two, mul_one] using Nat.mul_le_mul_left Q (show 1≤Q by omega)
    omega
  have fact : Q^3+1 = (Q+1)*F := by
    have mul := congrArg (fun v : ℕ => Q*v) hF
    change Q*(F+Q) = Q*(Q^2+1) at mul
    nlinarith only [mul,hF]
  have hpf : p ∣ F := by
    have hd : p ∣ q^e+1 := ⟨t,ht⟩
    rw [ee, pow_mul] at hd
    change p ∣ Q^3+1 at hd
    rw [fact] at hd
    exact (hp.dvd_mul.mp hd).resolve_left (fun d => by
      have := Nat.le_of_dvd (by omega : 0<Q+1) d
      omega)
  obtain ⟨s,hs⟩ := hpf
  have modF : F ≡ 1 [MOD Q] := by
    apply Nat.ModEq.add_right_cancel' Q
    rw [hF]
    have dQ : Q ∣ Q^2 := by rw [pow_two]; exact dvd_mul_right _ _
    simpa only [zero_add, Nat.add_comm 1 Q, Nat.modEq_iff_dvd] using
      (dQ.modEq_zero_nat.add_right 1).trans ((dvd_refl Q).zero_modEq_nat.add_right 1)
  have hsdiv : Q ∣ s+1 := complement (by exact ⟨x,hx⟩) (hs ▸ modF)
  have hsl := Nat.le_of_dvd (by omega : 0<s+1) hsdiv
  have b := Nat.mul_le_mul (show 3*Q ≤ p by omega) (show Q ≤ 2*s by omega)
  nlinarith only [b, hs, hF, hQ, show 9 ≤ Q*Q from Nat.mul_le_mul hQ hQ]

end OMA.DirectDonorThree

namespace OMA.DonorChainCertificate

theorem coefficients {x p : ℕ}
    (h : Relation.ReflTransGen (fun u v : ℕ => ∃ c, 2 ≤ c ∧ u + 1 = c * v) x p) :
    ∃ A B : ℕ, 1 ≤ A ∧ B < A ∧ x + B = A * p := by
  induction h with
  | refl => exact ⟨1, 0, by decide, by decide, by simp⟩
  | @tail y z _ hy ih =>
    obtain ⟨A, B, hA, hB, hAB⟩ := ih
    obtain ⟨c, hc, hy⟩ := hy
    have hAC : A * 2 ≤ A * c := Nat.mul_le_mul_left A hc
    refine ⟨A * c, B + A, by omega, by omega, ?_⟩
    calc
      x + (B + A) = A * y + A := by omega
      _ = A * (y + 1) := by ring
      _ = (A * c) * z := by rw [hy, Nat.mul_assoc]

theorem divisor_certificate {x p t : ℕ}
    (h : Relation.ReflTransGen (fun u v : ℕ => ∃ c, 2 ≤ c ∧ u + 1 = c * v) x p)
    (hx : t ∣ x) (hp : t ∣ p + 1) :
    ∃ A B : ℕ, 1 ≤ A ∧ B < A ∧ x + B = A * p ∧ t ∣ A + B ∧ t + 1 ≤ 2 * A := by
  obtain ⟨A, B, hA, hB, hAB⟩ := coefficients h
  have hsum : x + (A + B) = A * (p + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have htotal : t ∣ x + (A + B) := hsum ▸ dvd_mul_of_dvd_right hp A
  have hd : t ∣ A + B := (Nat.dvd_add_iff_right hx).mpr htotal
  have hle := Nat.le_of_dvd (show 0 < A + B by omega) hd
  exact ⟨A, B, hA, hB, hAB, hd, by omega⟩

theorem size_of_chain {x p r t : ℕ}
    (h : Relation.ReflTransGen (fun u v : ℕ => ∃ c, 2 ≤ c ∧ u + 1 = c * v) x p)
    (hx : t ∣ x) (ht : 1 < t) (hp : 2 * r * t ∣ p + 1) :
    r * t ^ 2 + (r - 1) * t ≤ x := by
  have htp : t ∣ p + 1 := dvd_trans (dvd_mul_left t (2 * r)) hp
  obtain ⟨A, B, hA, hB, hAB, _, hcoef⟩ := divisor_certificate h hx htp
  have hpge : 2 * r * t ≤ p + 1 := Nat.le_of_dvd (by omega) hp
  have hr : 0 < r := by
    by_contra! hz
    have : r = 0 := by omega
    simp [this] at hp
  have hrt : 0 < r * t := Nat.mul_pos hr (by omega)
  have hprod := Nat.mul_le_mul_left A hpge
  have hbound := Nat.mul_le_mul_right (r * t - 1) hcoef
  have hrt' : r * t - 1 + 1 = r * t := by omega
  have hr' : r - 1 + 1 = r := by omega
  nlinarith [congrArg (fun v : ℕ => (2 * A) * v) hrt',
    congrArg (fun v : ℕ => (t + 1) * v) hrt',
    congrArg (fun v : ℕ => v * t) hr']

theorem size_of_prime_power {q e p r k : ℕ}
    (h : Relation.ReflTransGen (fun u v : ℕ => ∃ c, 2 ≤ c ∧ u + 1 = c * v) (q ^ e) p)
    (hke : k ≤ e) (ht : 1 < q ^ k) (hp : 2 * r * q ^ k ∣ p + 1) :
    r * (q ^ k) ^ 2 + (r - 1) * q ^ k ≤ q ^ e :=
  size_of_chain h (pow_dvd_pow q hke) ht hp

end OMA.DonorChainCertificate

namespace OMA.DonorNearHalf

/-- The first cofactor is even. Each remaining simple edge has cofactor at least two. -/
theorem finite_certificate {x z c p q t u : ℕ} (hfirst : x + 1 = c * z)
    (hc2 : 2 ∣ c) (hc : 2 ≤ c)
    (hpath : Relation.ReflTransGen (fun a b : ℕ => ∃ d, 2 ≤ d ∧ a + 1 = d * b) z p)
    (hx : x = q * t ^ 2) (hp : p + 1 = u * t) (hq : 3 ≤ q) (hqt : q ≤ t) (hu : 6 ≤ u) :
    ∃ m : ℕ, Odd m ∧ q < u * m ∧ u * m ≤ 2 * q ∧ 2 * u ∣ q * t + m := by
  obtain ⟨A, B, hA, hB, hAB⟩ := OMA.DonorChainCertificate.coefficients hpath
  let C := c * A
  let D := 1 + c * B
  have hCD : D < C := by
    have := Nat.mul_le_mul_left c (show B + 1 ≤ A by omega)
    dsimp [C, D]
    nlinarith
  have hpos : 0 < D := by simp [D]
  have hcoef : x + D = C * p := by
    dsimp [C, D]
    calc
      x + (1 + c * B) = c * z + c * B := by omega
      _ = c * (z + B) := by ring
      _ = c * A * p := by rw [hAB]; ring
  have hsum : x + (C + D) = C * (p + 1) := by nlinarith
  have htx : t ∣ x := by rw [hx, pow_two]; exact dvd_mul_of_dvd_right (dvd_mul_right t t) q
  have htp : t ∣ p + 1 := hp ▸ dvd_mul_left t u
  have hd : t ∣ C + D := (Nat.dvd_add_iff_right htx).mpr (hsum ▸ dvd_mul_of_dvd_right htp C)
  obtain ⟨m, hm⟩ := hd
  have hmpos : 0 < m := by by_contra! h; simp [show m = 0 by omega] at hm; omega
  have hodd : Odd m := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨b, hb⟩
    obtain ⟨v, hv⟩ := hc2
    have hh := hm
    dsimp [D, C] at hh
    rw [hv, hb] at hh
    have bad : 2 * (v * A + v * B) + 1 = 2 * (t * b) := by nlinarith only [hh]
    omega
  have hcu : C * u = q * t + m := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < t by omega)
    rw [Nat.mul_assoc, ← hp, ← hsum, hx, hm]
    ring
  have hlo : q < u * m := by
    by_contra! h
    have b₁ := Nat.mul_le_mul_right t h
    have b₂ := Nat.mul_le_mul_right u (show C ≤ t * m by omega)
    nlinarith only [b₁, b₂, hcu, hmpos]
  have hupper : m * t * u < 2 * (q * t + m) := by
    have := Nat.mul_lt_mul_of_pos_right (show C + D < 2 * C by omega) (show 0 < u by omega)
    rw [hm] at this
    nlinarith only [this, hcu]
  have hmt : 2 * m < t := by
    by_contra! h
    have b₁ := Nat.mul_le_mul_right t hqt
    have b₂ := Nat.mul_le_mul_left (2 * t) h
    have b₃ := Nat.mul_le_mul_left (m * t) hu
    have b₄ := Nat.mul_le_mul_left m (show 1 ≤ t by omega)
    nlinarith only [b₁, b₂, b₃, b₄, hupper]
  have hhi : u * m ≤ 2 * q := by
    by_contra! h
    have := Nat.mul_le_mul_right t (show 2 * q + 1 ≤ u * m by omega)
    nlinarith only [this, hupper, hmt]
  refine ⟨m, hodd, hlo, hhi, ?_⟩
  obtain ⟨v, hv⟩ := hc2
  refine ⟨v * A, ?_⟩
  rw [← hcu]
  dsimp [C]
  rw [hv]
  ring

/-- The congruence for the near-half exponent has no solution at the three smallest odd primes. -/
theorem small_prime_exclusion {q k r u m : ℕ} (hsmall : q = 3 ∨ q = 5 ∨ q = 7)
    (hr : r.Prime) (hr3 : 3 ≤ r) (hrq : r ≠ q) (hru : 2 * r ∣ u)
    (hu : 6 ≤ u) (hm : Odd m) (hhi : u * m ≤ 2 * q)
    (hd : 2 * u ∣ q * q ^ k + m) : False := by
  have q7 : q ≤ 7 := by rcases hsmall with h | h | h <;> omega
  have mb := Nat.mul_le_mul_right m hu
  have m1 : m = 1 := by obtain ⟨b, hb⟩ := hm; omega
  subst m
  simp only [Nat.mul_one] at hhi
  have ru := Nat.le_of_dvd (show 0 < u by omega) hru
  have h4r : 4 * r ∣ q ^ (k + 1) + 1 := by
    have h := dvd_trans (Nat.mul_dvd_mul_left 2 hru) hd
    simpa only [pow_succ', ← Nat.mul_assoc] using h
  rcases hsmall with rfl | rfl | rfl
  · omega
  · have h4 := dvd_trans (dvd_mul_right 4 r) h4r
    have hmod := Nat.mod_eq_zero_of_dvd h4
    rw [Nat.add_mod, Nat.pow_mod] at hmod
    norm_num at hmod
  · have hrOdd := Nat.Prime.mod_two_eq_one_iff_ne_two hr |>.2 (by omega)
    have cases_r : r = 3 ∨ r = 5 := by omega
    rcases cases_r with rfl | rfl
    · have h3 := dvd_trans (by decide : 3 ∣ 4 * 3) h4r
      have hmod := Nat.mod_eq_zero_of_dvd h3
      rw [Nat.add_mod, Nat.pow_mod] at hmod
      norm_num at hmod
    · have hres (i : ℕ) : 7 ^ i % 20 = 1 ∨ 7 ^ i % 20 = 7 ∨
          7 ^ i % 20 = 9 ∨ 7 ^ i % 20 = 3 := by
        induction i with
        | zero => norm_num
        | succ i ih =>
          rw [pow_succ, Nat.mul_mod]
          rcases ih with h | h | h | h <;> rw [h] <;> decide
      have hmod : (7 ^ (k + 1) + 1) % 20 = 0 := Nat.mod_eq_zero_of_dvd h4r
      rw [Nat.add_mod] at hmod
      rcases hres (k + 1) with h | h | h | h <;> rw [h] at hmod <;> contradiction

/-- A charged simple descendant on its own root path has exponent gap at least two
at bases three, five, and seven whenever the general strict half bound is used. -/
theorem not_near_half {q k z c p r : ℕ} (hsmall : q = 3 ∨ q = 5 ∨ q = 7) (hk : 1 ≤ k)
    (hr : r.Prime) (hr3 : 3 ≤ r) (hrq : r ≠ q)
    (hfirst : q ^ (2 * k + 1) + 1 = c * z) (hc2 : 2 ∣ c) (hc : 2 ≤ c)
    (hpath : Relation.ReflTransGen (fun a b : ℕ => ∃ d, 2 ≤ d ∧ a + 1 = d * b) z p)
    (hpt : 2 * r * q ^ k ∣ p + 1) : False := by
  have hq : 3 ≤ q := by rcases hsmall with h | h | h <;> omega
  have hqt : q ≤ q ^ k := by
    simpa using Nat.pow_le_pow_right (show 0 < q by omega) hk
  have hx : q ^ (2 * k + 1) = q * (q ^ k) ^ 2 := by
    rw [pow_succ', Nat.mul_comm 2 k, pow_mul]
  obtain ⟨b, hb⟩ := hpt
  have bpos : 1 ≤ b := by by_contra! h; simp [show b = 0 by omega] at hb
  let u := (2 * r) * b
  have hp : p + 1 = u * q ^ k := by rw [hb]; dsimp [u]; ring
  have hu : 6 ≤ u := (show 6 ≤ 2 * r by omega).trans (by
    simpa [u] using Nat.mul_le_mul_left (2 * r) bpos)
  obtain ⟨m, hm, _, hhi, hd⟩ := finite_certificate hfirst hc2 hc hpath hx hp hq hqt hu
  exact small_prime_exclusion hsmall hr hr3 hrq (dvd_mul_right _ _) hu hm hhi hd

end OMA.DonorNearHalf

namespace OMA.DonorExternalCertificate

/-- A divisor of an external source starts a chain whose integral coefficients bound its offset. -/
theorem external_coefficients {x z p : ℕ} (hz : z ∣ x+1) (hzpos : 0 < z)
    (hchain : Relation.ReflTransGen (fun u v : ℕ => ∃ c, 2 ≤ c ∧ u+1 = c*v) z p) :
    ∃ C D : ℕ, 0 < C ∧ C < D ∧ D ≤ 2*C ∧ x+D = C*(p+1) ∧
      ∀ t : ℕ, t ∣ p+1 → t ∣ x+D := by
  obtain ⟨A, B, hA, hB, hs⟩ := OMA.DonorChainCertificate.coefficients hchain
  let h := (x+1)/z
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos x) hz) hzpos
  have hx : x+1 = h*z := (Nat.div_mul_cancel hz).symm
  have hb : h*(B+1) ≤ h*A := Nat.mul_le_mul_left h (by omega)
  have heq : x + (1+h*(A+B)) = (h*A)*(p+1) := by
    have hh' : h*(z+B) = h*(A*p) := congrArg (fun s : ℕ => h*s) hs
    nlinarith
  refine ⟨h*A, 1+h*(A+B), Nat.mul_pos hh hA, ?_, ?_, heq, ?_⟩
  · rw [Nat.mul_add]
    omega
  · simp only [Nat.mul_add, Nat.mul_one] at hb ⊢
    omega
  · intro t ht
    rw [heq]
    exact dvd_mul_of_dvd_right ht _

/-- The cofactor of an odd divisor of one plus an odd prime power is even and at least two. -/
theorem even_external_cofactor {q e z : ℕ} (hq : Odd q) (hz : Odd z) (hd : z ∣ q^e+1) :
    ∃ c : ℕ, 2 ∣ c ∧ 2 ≤ c ∧ q^e+1 = c*z := by
  obtain ⟨c, hc⟩ := hd
  have h2 : 2 ∣ q^e+1 := ((hq.pow).add_odd odd_one).two_dvd
  rw [hc] at h2
  have he : 2 ∣ c := (Nat.prime_two.dvd_mul.mp h2).resolve_left hz.not_two_dvd_nat
  have hpos : 0 < c := by
    by_contra! h
    have hzero : c = 0 := by omega
    simp [hzero] at hc
  exact ⟨c, he, Nat.le_of_dvd hpos he, hc.trans (Nat.mul_comm _ _)⟩

end OMA.DonorExternalCertificate

namespace OMA.DonorChain

theorem repeated_power_exponent {q e k r : ℕ} (hq : 1 < q) (hr : 2 ≤ r)
    (h : r * (q^k)^2 + (r-1) * q^k ≤ q^e) : 2*k < e := by
  have ht : 0 < q^k := by positivity
  have hlt : q^(2*k) < q^e := by
    rw [Nat.mul_comm 2 k, pow_mul]
    have hpow : 0 < (q^k)^2 := by positivity
    have hh := Nat.mul_le_mul_right ((q^k)^2) hr
    omega
  by_contra! hle
  exact hlt.not_ge (Nat.pow_le_pow_right (by omega) hle)

/-- After cancelling the shared prime power, the remaining power strictly exceeds the multiplier. -/
theorem repeated_power_multiplier {q e k r : ℕ} (hq : 1 < q) (hr : 2 ≤ r)
    (h : r * (q^k)^2 + (r-1) * q^k ≤ q^e) : r < q^(e-2*k) := by
  have he : 2*k < e := repeated_power_exponent hq hr h
  have ht : 0 < q^k := by positivity
  have hp : 0 < (r-1) * q^k := Nat.mul_pos (by omega) ht
  have hc : r * (q ^ k)^2 < q^e := by omega
  have he' : e = (e-2*k) + k*2 := by omega
  rw [he', pow_add, pow_mul] at hc
  exact lt_of_mul_lt_mul_right' hc

end OMA.DonorChain

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ E : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)
    let R := n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t ≠ 1)
    4 ≤ S.card → 4 ≤ n.factorization 2 → q ∈ R →
    ∀ p r : ℕ, p ∈ S → r ∈ S → r ∣ p+1 →
    let k := (p+1).factorization q
    let e := n.factorization q
    0 < k →
    p ∣ q^e+1 → 3*k < e → k ≤ E

def H2 : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ E : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)
    let R := n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t ≠ 1)
    4 ≤ S.card → 4 ≤ n.factorization 2 → q ∈ R →
    ∀ p r : ℕ, p ∈ S → r ∈ S → r ∣ p+1 →
    let k := (p+1).factorization q
    let e := n.factorization q
    0 < k →
    ¬ p ∣ q^e+1 →
    (∃ z ∈ S, z ∣ q^e+1 ∧ Relation.ReflTransGen (fun u v : ℕ =>
        u ∈ S ∧ v ∈ S ∧ v ∣ u+1 ∧ ∃ c : ℕ, 2 ≤ c ∧ u+1 = c*v) z p) →
    2*k < e → r < q^(e-2*k) →
    ((q = 3 ∨ q = 5 ∨ q = 7) → 2*k+2 ≤ e) → k ≤ E

def H3 : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ E : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)
    let R := n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t ≠ 1)
    4 ≤ S.card → 4 ≤ n.factorization 2 → q ∈ R →
    ∀ p r : ℕ, p ∈ S → r ∈ S → r ∣ p+1 →
    let k := (p+1).factorization q
    let e := n.factorization q
    0 < k →
    ¬ p ∣ q^e+1 →
    ∀ s ∈ n.primeFactors, s ≠ q → (s = 2 ∨ s ∈ R) →
    (∃ z ∈ S, z ∣ s^(n.factorization s)+1 ∧ Relation.ReflTransGen (fun u v : ℕ =>
        u ∈ S ∧ v ∈ S ∧ v ∣ u+1 ∧ ∃ c : ℕ, 2 ≤ c ∧ u+1 = c*v) z p) →
    (∃ C D : ℕ, 0 < C ∧ C < D ∧ D ≤ 2*C ∧
      s^(n.factorization s)+D = C*(p+1) ∧ q^k ∣ s^(n.factorization s)+D) → k ≤ E

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 q hq hq2
  obtain ⟨E1, b1⟩ := h1 q hq hq2
  obtain ⟨E2, b2⟩ := h2 q hq hq2
  obtain ⟨E3, b3⟩ := h3 q hq hq2
  refine ⟨max E1 (max E2 E3), ?_⟩
  intro n hn
  let S := n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)
  let R := n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t ≠ 1)
  let T := S.filter (fun t => ∃ r ∈ S, r ∣ t+1)
  let A := T.filter (fun t => ∃ r ∈ R, r ∣ t+1)
  change 4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 → q ∈ R →
    ∀ p ∈ A, (p+1).factorization q ≤ _
  intro hSc _ ha hqR p hpA
  obtain ⟨hpT, _⟩ := Finset.mem_filter.mp hpA
  obtain ⟨hpS, r, hrS, hdr⟩ := Finset.mem_filter.mp hpT
  obtain ⟨hke, hdiv, hsize⟩ := OMA.MixedDonorDivisibility.mixed_child_data hn hpS hqR hrS hdr
  have pp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
  have rp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrS).1
  have hr2 := (Finset.mem_filter.mp hrS).2.1
  have hr3 : 3 ≤ r := by have := rp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hrq : r ≠ q := by
    intro heq
    have hr1 := (Finset.mem_filter.mp hrS).2.2
    have hq1 := (Finset.mem_filter.mp hqR).2.2
    exact hq1 (heq ▸ hr1)
  let k := (p+1).factorization q
  let e := n.factorization q
  change k ≤ _
  by_cases hk : 0 < k
  · have qt : q^k ∣ p+1 := dvd_trans (dvd_mul_left (q^k) (2*r)) hdiv
    by_cases direct : p ∣ q^e+1
    · have three := OMA.DirectDonorThree.bound pp hq3 hk hke qt hsize direct
      exact (b1 n hn hSc ha hqR p r hpS hrS hdr hk direct three).trans (le_max_left _ _)
    · obtain ⟨s, hs, terminal, z, hz, firstEdge, path⟩ := OMA.DonorOrigin.origin hn hpS
      have numeric := OMA.DonorOrigin.numeric_chain path
      by_cases same : s = q
      · subst s
        have full := OMA.DonorOrigin.power_chain hs hq2 hz firstEdge numeric
        have hpow : 1 < q^k := one_lt_pow₀ (by omega) (by omega)
        have hbound := OMA.DonorChainCertificate.size_of_prime_power full hke hpow hdiv
        have two := OMA.DonorChain.repeated_power_exponent (by omega : 1 < q) (by omega : 2 ≤ r) hbound
        have child := OMA.DonorChain.repeated_power_multiplier (by omega : 1 < q) (by omega : 2 ≤ r) hbound
        have near (small : q = 3 ∨ q = 5 ∨ q = 7) : 2*k+2 ≤ e := by
          by_contra! near
          have ee : e = 2*k+1 := by omega
          obtain ⟨c, evenC, hc, init⟩ := OMA.DonorExternalCertificate.even_external_cofactor
            (hq.odd_of_ne_two hq2) ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hz).1).odd_of_ne_two
              (Finset.mem_filter.mp hz).2.1) firstEdge
          change q^e+1 = c*z at init
          rw [ee] at init
          exact OMA.DonorNearHalf.not_near_half small hk rp hr3 hrq init evenC hc numeric hdiv
        exact ((b2 n hn hSc ha hqR p r hpS hrS hdr hk direct ⟨z,hz,firstEdge,path⟩ two child near).trans
          (le_max_left _ _)).trans (le_max_right _ _)
      · have reason : s=2 ∨ s∈R := by
          by_cases h : s=2
          · exact Or.inl h
          · exact Or.inr (Finset.mem_filter.mpr ⟨hs,h,terminal.resolve_left h⟩)
        obtain ⟨C,D,hC,hCD,hD,hid,hdvd⟩ := OMA.DonorExternalCertificate.external_coefficients
          firstEdge (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hz).1).pos numeric
        exact ((b3 n hn hSc ha hqR p r hpS hrS hdr hk direct s hs same reason
          ⟨z,hz,firstEdge,path⟩ ⟨C,D,hC,hCD,hD,hid,hdvd _ qt⟩).trans
          (le_max_right _ _)).trans (le_max_right _ _)
  · omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
