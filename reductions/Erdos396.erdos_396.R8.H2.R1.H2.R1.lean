import OMAReductions.R_Erdos396_erdos_396_R8_H2_R1
import Mathlib

/-!
# A density-zero sieve for cofactor carry failures in any finite prime band

Along @Cameron-Lyons's primorial-power progression, a missed cofactor carry for
a fixed prime p restricts every base-p digit of the cofactor to an alphabet
of size (p+1)/2. Directly encoding these digits gives a uniform bound over
the band B < p ≤ R and all k+1 shifts. For every fixed R and U, the total
number of exceptional progression indices is at most T/U once T is large.

The two outstanding estimates concern primes larger than a freely chosen
cutoff. First count windows whose prime factors are at most the square-root
threshold, then retain a positive fraction by enforcing carries for the
remaining medium primes. The carry criterion is adapted from PR #81420.
-/

namespace OMA.R_Erdos396_erdos_396_R8_H2_R1_H2_R1
open Finset
open scoped Classical

theorem centralBinom_factorization_eq_carries {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, two_mul n]
  rw [padicValNat_choose' (p := p) (n := n) (k := n) (b := Nat.log p (n + n) + 1)
    (Nat.lt_succ_self _)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, two_mul]
  omega

lemma high_digit_gives_carry {p n r : ℕ} (hp : p.Prime)
    (hd : p ≤ 2 * ((n / p ^ r) % p)) :
    r + 1 ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
  have hp1 : 1 < p := hp.one_lt
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hdig_le : (n / p ^ r) % p ≤ n / p ^ r := Nat.mod_le _ _
  have hpow_le_2n : p ^ (r + 1) ≤ 2 * n := by
    calc p ^ (r + 1)
        = p * p ^ r := by rw [pow_succ']
      _ ≤ (2 * ((n / p ^ r) % p)) * p ^ r := Nat.mul_le_mul_right (p ^ r) hd
      _ ≤ (2 * (n / p ^ r)) * p ^ r :=
          Nat.mul_le_mul_right (p ^ r) (Nat.mul_le_mul_left 2 hdig_le)
      _ = 2 * ((n / p ^ r) * p ^ r) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n (p ^ r))
  have hlog : r + 1 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp1 hpow_le_2n
  have hmod_ge : ((n / p ^ r) % p) * p ^ r ≤ n % p ^ (r + 1) := by
    set q := (n / p ^ r) / p
    set d := (n / p ^ r) % p
    set rem := n % p ^ r
    have hdiv1 : n = p ^ r * (n / p ^ r) + rem := (Nat.div_add_mod n (p ^ r)).symm
    have hdiv2 : n / p ^ r = p * q + d := (Nat.div_add_mod (n / p ^ r) p).symm
    have hn_eq : n = d * p ^ r + rem + p ^ (r + 1) * q := by
      rw [hdiv1, hdiv2, pow_succ']
      ring
    have hd_lt : d < p := Nat.mod_lt _ hp.pos
    have hrem_lt : rem < p ^ r := Nat.mod_lt _ hpr_pos
    have hlt_pow : d * p ^ r + rem < p ^ (r + 1) := by
      have h1 : (d + 1) * p ^ r ≤ p * p ^ r := Nat.mul_le_mul_right (p ^ r) hd_lt
      rw [pow_succ']
      linarith [Nat.add_mul d 1 (p ^ r)]
    have hmod_eq : n % p ^ (r + 1) = d * p ^ r + rem := by
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_pow]
    rw [hmod_eq]
    exact Nat.le_add_right _ _
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    calc p ^ (r + 1)
        = p * p ^ r := by rw [pow_succ']
      _ ≤ (2 * ((n / p ^ r) % p)) * p ^ r := Nat.mul_le_mul_right (p ^ r) hd
      _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (n % p ^ (r + 1)) := Nat.mul_le_mul_left 2 hmod_ge
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlog⟩, hcarry⟩

/- The two carry identities preceding these lemmas are adapted from
@TheBarLab's reduction in PR 81420. The restricted digit counting argument
is applied directly to the cofactor along the progression. -/

private theorem low_of_failure {p q : ℕ} (hp : p.Prime)
    (hfail : ¬ p ∣ Nat.centralBinom q) (r : ℕ) :
    (q / p^r) % p < (p+1)/2 := by
  by_contra! h
  have hcarry := high_digit_gives_carry hp (n := q) (r := r) (by omega)
  have hpos : 0 < (Nat.centralBinom q).factorization p := by
    rw [centralBinom_factorization_eq_carries hp]
    exact card_pos.mpr ⟨r+1,hcarry⟩
  exact hfail (Nat.dvd_of_factorization_pos hpos.ne')

/-- Count integers with specified lower d digits in an alphabet of size a.
The leading quotient ranges over b possibilities. -/
private theorem digit_alphabet {p a : ℕ} (hp : 0 < p) (d b : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n < b*p^d ∧ ∀ r < d, (n/p^r)%p < a) :
    S.card ≤ b*a^d := by
  induction d generalizing S with
  | zero =>
    simpa using card_le_card (show S ⊆ range b by
      intro x hx
      exact mem_range.mpr (by simpa using (hs x hx).1))
  | succ d ih =>
    let V := S.image (fun n => n/p)
    have hv (v) (h : v ∈ V) : v < b*p^d ∧ ∀ r < d, (v/p^r)%p < a := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      constructor
      · apply (Nat.div_lt_iff_lt_mul hp).mpr
        simpa only [pow_succ, Nat.mul_assoc] using (hs x hx).1
      · intro r hr
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact (hs x hx).2 (r+1) (by omega)
    have hc : S.card ≤ (V ×ˢ range a).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n/p,n%p))
      · intro n hn
        refine mem_product.mpr ⟨mem_image_of_mem _ hn,mem_range.mpr ?_⟩
        simpa using (hs n hn).2 0 (by omega)
      · intro n _ m _ h
        obtain ⟨hd,hr⟩ := Prod.mk.inj h
        have a₁ := Nat.div_add_mod n p
        have a₂ := Nat.div_add_mod m p
        rw [hd,hr] at a₁
        omega
    rw [card_product,card_range] at hc
    exact hc.trans (by simpa [pow_succ,Nat.mul_assoc] using Nat.mul_le_mul_right a (ih V hv))

/-- A fixed p and shift i contribute few failures. Counting cofactors directly
costs a factor M but does not require inverting the progression modulo p. -/
private theorem one_prime {M k T R i p d : ℕ} (hM : k+1 < M) (hi : i ≤ k)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hR : p ≤ R) (hT : R^d ≤ T)
    (S : Finset ℕ) (hs : ∀ t ∈ S, t < T ∧ p ∣ M*(t+1)-1-i ∧
      ¬ p ∣ Nat.centralBinom ((M*(t+1)-1-i)/p)) :
    3^d*S.card ≤ 2^d*((M+1)*T) := by
  let q (t : ℕ) := (M*(t+1)-1-i)/p
  let Q := S.image q
  let b := M*T/p^d+1
  have pp : 0 < p^d := pow_pos hp.pos d
  have mt (t : ℕ) : i+1 ≤ M*(t+1) := by
    calc
      _ ≤ M := by omega
      _ ≤ M*(t+1) := Nat.le_mul_of_pos_right M (by omega)
  have inj : Set.InjOn q (S : Set ℕ) := by
    intro t ht s h_s h
    have dt := Nat.div_mul_cancel (hs t ht).2.1
    have ds := Nat.div_mul_cancel (hs s h_s).2.1
    change q t * p = _ at dt
    change q s * p = _ at ds
    rw [h] at dt
    have mt₁ := mt t
    have mt₂ := mt s
    have same : M*(t+1) = M*(s+1) := by omega
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) same
    omega
  have hQ (u) (hu : u ∈ Q) :
      u < b*p^d ∧ ∀ r < d, (u/p^r)%p < (p+1)/2 := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    obtain ⟨htT,hd,hf⟩ := hs t ht
    refine ⟨?_,fun r _ => low_of_failure hp hf r⟩
    have u1 : q t ≤ M*(t+1) := (Nat.div_le_self _ _).trans (by omega)
    have u2 : M*(t+1) ≤ M*T := Nat.mul_le_mul_left M (by omega)
    have rem := Nat.mod_lt (M*T) pp
    have recon := Nat.div_add_mod (M*T) (p^d)
    dsimp only [b]
    rw [Nat.add_mul,one_mul,Nat.mul_comm (M*T/p^d)]
    omega
  have bound := digit_alphabet hp.pos d b Q hQ
  have eqc : Q.card = S.card := Finset.card_image_of_injOn inj
  rw [eqc] at bound
  have digit : 3*((p+1)/2) ≤ 2*p := by omega
  have bnd : b*p^d ≤ (M+1)*T := by
    dsimp only [b]
    rw [Nat.add_mul,one_mul,Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) ((Nat.pow_le_pow_left hR d).trans hT)
  calc
    3^d * S.card ≤ 3^d * (b*((p+1)/2)^d) := Nat.mul_le_mul_left _ bound
    _ = b * (3*((p+1)/2))^d := by rw [mul_pow]; ring
    _ ≤ b * (2*p)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left digit d)
    _ = 2^d * (b*p^d) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ bnd

/-- Any finite cutoff R can be taken out of the cofactor condition. For every
epsilon denominator U the low-prime exceptions have cardinality at most T/U
for all sufficiently large T. -/
private theorem finite_band {M k B R U : ℕ} (hM : k+1 < M) (hB : 2 ≤ B) (hU : 0 < U) :
    ∃ L : ℕ, ∀ T ≥ L, ∃ bad : Finset ℕ, bad.card ≤ T/U ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → p ≤ R →
        p ∣ M*(t+1)-1-i → ¬ p ∣ Nat.centralBinom ((M*(t+1)-1-i)/p) → t ∈ bad := by
  classical
  let K := U*(k+1)*(R+1)*(M+1)
  let d := 2*K
  have absorb : K*2^d ≤ 3^d := by
    have h : K ≤ 2^K := Nat.le_of_lt Nat.lt_two_pow_self
    calc K*2^d ≤ 2^K * 2^d := Nat.mul_le_mul_right _ h
         _ = (2*(2^2))^K := by simp only [d,pow_mul,mul_pow]
         _ ≤ (3^2)^K := Nat.pow_le_pow_left (by decide : 2*2^2 ≤ 3^2) K
         _ = 3^d := by simp only [d,pow_mul]
  refine ⟨R^d,?_⟩
  intro T hT
  let F (s : ℕ × ℕ) := (range T).filter (fun t => s.2.Prime ∧ B < s.2 ∧
    s.2 ∣ M*(t+1)-1-s.1 ∧ ¬ s.2 ∣ Nat.centralBinom ((M*(t+1)-1-s.1)/s.2))
  let I := range (k+1) ×ˢ range (R+1)
  let bad := I.biUnion F
  refine ⟨bad,?_,?_⟩
  · have each (s) (hs : s ∈ I) : 3^d*(F s).card ≤ 2^d*((M+1)*T) := by
      obtain ⟨hi,hp⟩ := mem_product.mp hs
      have hil := mem_range.mp hi
      have hpl := mem_range.mp hp
      by_cases h : s.2.Prime ∧ B < s.2
      · apply one_prime hM (by omega : s.1 ≤ k) h.1 (by omega) (by omega : s.2 ≤ R) hT
        intro t ht
        obtain ⟨ht,h'⟩ := mem_filter.mp ht
        exact ⟨mem_range.mp ht,h'.2.2⟩
      · have emp : F s = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro t ht
          obtain ⟨_,h'⟩ := mem_filter.mp ht
          exact h ⟨h'.1,h'.2.1⟩
        simp [emp]
    have total : 3^d*bad.card ≤ (k+1)*(R+1)*(2^d*((M+1)*T)) := by
      calc _ ≤ 3^d*∑ s ∈ I, (F s).card := Nat.mul_le_mul_left _ card_biUnion_le
           _ = ∑ s ∈ I, 3^d*(F s).card := Finset.mul_sum _ _ _
           _ ≤ ∑ _s ∈ I, 2^d*((M+1)*T) := Finset.sum_le_sum each
           _ = _ := by simp [I, Nat.mul_assoc]
    apply (Nat.le_div_iff_mul_le hU).mpr
    have hb : 3^d*(bad.card*U) ≤ 3^d*T := calc
      3^d * (bad.card*U) = U*(3^d*bad.card) := by ring
      _ ≤ U*((k+1)*(R+1)*(2^d*((M+1)*T))) := Nat.mul_le_mul_left U total
      _ = (K*2^d)*T := by dsimp [K]; ring
      _ ≤ 3^d*T := Nat.mul_le_mul_right T absorb
    exact Nat.le_of_mul_le_mul_left hb (by positivity)
  · intro t ht i hi p pp bp rp hd hf
    exact mem_biUnion.mpr ⟨(i,p),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
      mem_filter.mpr ⟨mem_range.mpr ht,pp,bp,hd,hf⟩⟩

/-- Smooth-window abundance for the tail. The factor U absorbs any fixed
loss in the subsequent cofactor carry sieve. -/
def H1 : Prop :=
  ∀ k U : ℕ, 0 < U → ∃ B : ℕ, 2*k+2 ≤ B ∧
    let M := ∏ q ∈ (Icc 1 B).filter Nat.Prime, q^(k+1)
    ∀ R ≥ B, ∀ L : ℕ, ∃ T ≥ L,
      let S := (range T).filter (fun t => ∀ i ≤ k, ∀ p : ℕ,
        p.Prime → R < p → p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1-i))
      U*((k+1)*(T/B + Nat.sqrt (M*T) + 1)) < S.card

/-- Beyond an arbitrarily large cutoff, a positive fraction of smooth windows
survive the medium-prime cofactor carry tests. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, 2*k+2 ≤ B →
    let M := ∏ q ∈ (Icc 1 B).filter Nat.Prime, q^(k+1)
    ∀ R₀ ≥ B, ∃ R ≥ R₀, ∃ L : ℕ, ∀ T ≥ L,
      let S := (range T).filter (fun t => ∀ i ≤ k, ∀ p : ℕ,
        p.Prime → R < p → p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1-i))
      S.card ≤ D*(S.filter (fun t => ∀ i ≤ k, ∀ p : ℕ, p.Prime → R < p →
        p^2 ≤ 2*(M*(t+1)-1-i) → p ∣ M*(t+1)-1-i →
        p ∣ Nat.centralBinom ((M*(t+1)-1-i)/p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R8_H2_R1.H2 := by
  classical
  intro smooth carry k
  obtain ⟨D,hD,hc⟩ := carry k
  obtain ⟨B,hB,hs⟩ := smooth k (2*D) (by omega)
  let M := ∏ q ∈ (Icc 1 B).filter Nat.Prime, q^(k+1)
  have hM : k+1 < M := OMA.R_Erdos396_erdos_396_R8_H2_R1.primorial_pow_ge_succ_succ hB
  obtain ⟨R,hR,L,hc'⟩ := hc B hB (B+1) (by omega)
  obtain ⟨L',hlow⟩ := finite_band (B := B) (R := R) (U := B) hM (by omega) (by omega)
  obtain ⟨T,hT,hsc⟩ := hs R (by omega) (max L L')
  let S := (range T).filter (fun t => ∀ i ≤ k, ∀ p : ℕ, p.Prime → R < p →
    p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1-i))
  let G := S.filter (fun t => ∀ i ≤ k, ∀ p : ℕ, p.Prime → R < p →
    p^2 ≤ 2*(M*(t+1)-1-i) → p ∣ M*(t+1)-1-i → p ∣ Nat.centralBinom ((M*(t+1)-1-i)/p))
  let C := (k+1)*(T/B + Nat.sqrt (M*T) + 1)
  change 2*D*C < S.card at hsc
  have hg : S.card ≤ D*G.card := hc' T ((le_max_left ..).trans hT)
  obtain ⟨bad,hbad,hcover⟩ := hlow T ((le_max_right ..).trans hT)
  have ample : 2*C < G.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    calc D*(2*C) = 2*D*C := by ring
         _ < S.card := hsc
         _ ≤ D*G.card := hg
  have hsmall : bad.card ≤ C := by
    apply hbad.trans
    dsimp only [C]
    calc T/B ≤ T/B + Nat.sqrt (M*T) + 1 := by omega
         _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hremain : G.card ≤ (G \ bad).card + bad.card := by
    apply (Finset.card_le_card (show G ⊆ (G \ bad) ∪ bad by
      intro t ht
      by_cases hb : t ∈ bad
      · exact mem_union_right _ hb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ht,hb⟩))).trans
    exact card_union_le _ _
  refine ⟨B,hB,T,G \ bad,?_,by change C < _; omega,?_⟩
  · intro t ht
    exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp ht).1).1).1
  · intro t ht p pp bp
    dsimp only
    intro i hi hd
    obtain ⟨hg',hnb⟩ := mem_sdiff.mp ht
    obtain ⟨hst,hm⟩ := mem_filter.mp hg'
    obtain ⟨htT,hsm⟩ := mem_filter.mp hst
    by_cases rp : R < p
    · exact hm i hi p pp rp (hsm i hi p pp rp hd) hd
    · by_contra hf
      exact hnb (hcover t (mem_range.mp htT) i hi p pp bp (by omega) hd hf)

end OMA.R_Erdos396_erdos_396_R8_H2_R1_H2_R1
