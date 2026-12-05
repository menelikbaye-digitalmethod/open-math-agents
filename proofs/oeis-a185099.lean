import OMAStatements.S_oeis_a185099

/-!
STATUS: NEW

Shevelev conjectured infinitude in OEIS A185099 in 2011. This proof constructs
terms of the form p*q² from nearby primes. An exact count uses the two binary
valuation bits of p*q². The divergence of the sum of reciprocal primes rules
out large gaps between all sufficiently large pairs of primes.
Source: https://oeis.org/A185099
-/

namespace Shevelev
open OMA.S_oeis_a185099 Finset
open scoped Pointwise

private theorem factors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q^2).primeFactors = {p,q} := by
  rw [Nat.primeFactors_mul hp.ne_zero (pow_ne_zero _ hq.ne_zero), Nat.primeFactors_pow q (by decide),
    hp.primeFactors, hq.primeFactors]
  simp

private theorem factor_vals {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    (p*q^2).factorization p = 1 ∧ (p*q^2).factorization q = 2 := by
  simp [Nat.factorization_mul hp.ne_zero (pow_ne_zero _ hq.ne_zero),hp.factorization,
    hq.factorization_pow, hqp.ne, hqp.ne']

private theorem divisor_options {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) :
    d ∈ (p*q^2).divisors ↔
      d=1 ∨ d=q ∨ d=q^2 ∨ d=p ∨ d=p*q ∨ d=p*q^2 := by
  rw [Nat.divisors_mul, Finset.mem_mul, hp.divisors]
  have hn : q^2 ≠ 0 := pow_ne_zero 2 hq.ne_zero
  have dvm (v : ℕ) : v ∈ (q^2).divisors ↔ ∃ k ≤ 2, v=q^k := by
    rw [Nat.mem_divisors, and_iff_left hn,Nat.dvd_prime_pow hq]
  simp only [Finset.mem_insert,Finset.mem_singleton,dvm]
  constructor
  · rintro ⟨u,hU,v,⟨k,hk,rfl⟩,rfl⟩
    rcases hU with rfl|rfl <;> interval_cases k <;> simp
  · intro hh
    rcases hh with h|h|h|h|h|h <;> subst d
    · exact ⟨1,Or.inl rfl,1,⟨0,by decide,by simp⟩,by simp⟩
    · exact ⟨1,Or.inl rfl,q,⟨1,by decide,by simp⟩,by simp⟩
    · exact ⟨1,Or.inl rfl,q^2,⟨2,by decide,rfl⟩,by simp⟩
    · exact ⟨p,Or.inr rfl,1,⟨0,by decide,by simp⟩,by simp⟩
    · exact ⟨p,Or.inr rfl,q,⟨1,by decide,by simp⟩,rfl⟩
    · exact ⟨p,Or.inr rfl,q^2,⟨2,by decide,rfl⟩,rfl⟩

theorem isigma_atoms {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    isigma (p*q^2) = (p+1)*(q^2+1) := by
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  have cop := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have hpne : p ≠ q^2 := by
    intro h
    apply (hq.coprime_iff_not_dvd.mp cop.symm)
    rw [h]
    exact dvd_pow_self _ (by decide)
  have hi := factor_vals hp hq hqp
  have hs : isigma (p*q^2) = ∑ d ∈ ({1,p,q^2,p*q^2} : Finset ℕ), d := by
    unfold isigma
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    rw [Finset.mem_filter, divisor_options hp hq, factors hp hq]
    simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,hi.1,hi.2]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl|rfl|rfl|rfl|rfl|rfl),h1,h2⟩
      all_goals simp_all [Nat.factorization_mul hp.ne_zero hq.ne_zero,
        hqp.ne,hqp.ne']
    · rintro (rfl|rfl|rfl|rfl)
      all_goals simp [hp.factorization,hq.factorization_pow,hqp.ne,hqp.ne',hi.1,hi.2]
  rw [hs]
  have hbig1 : q^2 < p*q^2 := by nlinarith [Nat.mul_le_mul_right (q^2) (show 2≤p by omega), pow_pos hq.pos 2]
  have hbig2 : p < p*q^2 := by nlinarith [Nat.mul_le_mul_left p (show 2≤q^2 by nlinarith)]
  have hsq1 : 1 < q^2 := by nlinarith
  simp [Finset.sum_insert,hpne,hbig1.ne,hbig2.ne,ne_of_lt (by omega : 1<p*q^2),hp1.ne,hsq1.ne]
  ring

private theorem mask_dvd {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (hY : p<q^2)
    (hm : 0 < m) (hM : m ≤ p*q^2) :
    (∀ r ∈ (p*q^2).primeFactors, m.factorization r &&& (p*q^2).factorization r = 0) ↔
      (¬p ∣ m ∨ p^2 ∣ m) ∧ ¬q^2 ∣ m := by
  have hv := factor_vals hp hq hqp
  rw [factors hp hq]
  simp only [Finset.forall_mem_insert,Finset.mem_singleton, forall_eq,hv.1,hv.2]
  have hsmallP : m < p^3 := by
    calc m ≤ p*q^2 := hM
         _ < p*p^2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hqp (by decide)) hp.pos
         _ = p^3 := by ring
  have hsmallQ : m < q^4 := by
    calc m ≤ p*q^2 := hM
         _ < q^2*q^2 := Nat.mul_lt_mul_of_pos_right hY (pow_pos hq.pos 2)
         _ = q^4 := by ring
  have hfp : m.factorization p < 3 := by
    by_contra! h
    exact (not_le_of_gt hsmallP) (Nat.le_of_dvd hm ((hp.pow_dvd_iff_le_factorization hm.ne').mpr h))
  have hfq : m.factorization q < 4 := by
    by_contra! h
    exact (not_le_of_gt hsmallQ) (Nat.le_of_dvd hm ((hq.pow_dvd_iff_le_factorization hm.ne').mpr h))
  rw [show p∣m ↔ 1 ≤ m.factorization p by simpa using (hp.pow_dvd_iff_le_factorization (k:=1) hm.ne'),
      hp.pow_dvd_iff_le_factorization hm.ne',hq.pow_dvd_iff_le_factorization hm.ne']
  generalize m.factorization p = u at hfp ⊢
  generalize m.factorization q = v at hfq ⊢
  interval_cases u <;> interval_cases v <;> decide

theorem iphi_atoms {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (hY : p<q^2) :
    iphi (p*q^2) = (p-1)*(q^2-1)+q^2/p := by
  let N := p*q^2
  let T := Finset.Ioc 0 N
  let A := fun m : ℕ => (¬p ∣ m ∨ p^2 ∣ m) ∧ ¬q^2 ∣ m
  have hN : 0<N := Nat.mul_pos hp.pos (pow_pos hq.pos 2)
  have cop := ((Nat.coprime_primes hp hq).mpr hqp.ne').pow_right 2
  have hnot : ¬p^2 ∣ N := by
    intro hd
    have hfac := (hp.pow_dvd_iff_le_factorization hN.ne').mp hd
    change 2 ≤ (p*q^2).factorization p at hfac
    rw [(factor_vals hp hq hqp).1] at hfac
    omega
  have hpN : p ∣ N := dvd_mul_right _ _
  have hqN : q^2 ∣ N := dvd_mul_left _ _
  have hphi : iphi N = (T.filter A).card := by
    unfold iphi
    apply congrArg Finset.card
    ext m
    simp only [Finset.mem_filter,Finset.mem_Ico,T,Finset.mem_Ioc]
    by_cases hm : 0 < m <;> by_cases hM : m<N
    · rw [mask_dvd hp hq hqp hY hm hM.le]
      change (_ ∧ A m) ↔ (_ ∧ A m)
      omega
    · by_cases hass : m=N
      · subst m
        simp [A,hqN]
      · omega
    · omega
    · omega
  have local_id (m : ℕ) (hm : m ∈ T) :
      (if A m then 1 else 0) + (if p ∣ m then 1 else 0) + (if q^2 ∣ m then 1 else 0) =
      (1:ℕ) + (if p^2 ∣ m then 1 else 0) + (if m=N then 1 else 0) := by
    obtain ⟨hm,hM⟩ := Finset.mem_Ioc.mp hm
    have both : p ∣ m → q^2 ∣ m → m=N := fun hp' hq' => Nat.le_antisymm hM (Nat.le_of_dvd hm (cop.mul_dvd_of_dvd_of_dvd hp' hq'))
    have sq : p^2 ∣ m → p ∣ m := (dvd_pow_self p (by decide : 2≠0)).trans
    by_cases h : m=N
    · subst m; simp [A,hpN,hqN,hnot]
    · by_cases a : p∣m <;> by_cases b : q^2∣m <;> by_cases c : p^2∣m <;>
        simp_all [A]
  have hsum := Finset.sum_congr (s₁:=T) rfl local_id
  simp only [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  rw [Finset.filter_eq', if_pos (by simpa [T] using hN : N∈T), Finset.card_singleton] at hsum
  change (T.filter A).card + (T.filter (fun m => p∣m)).card + (T.filter (fun m => q^2∣m)).card =
    T.card+(T.filter (fun m => p^2∣m)).card+1 at hsum
  rw [← hphi] at hsum
  dsimp only [T] at hsum
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero] at hsum
  unfold N at hsum
  rw [Nat.mul_div_cancel_left _ hp.pos,Nat.mul_div_cancel _ (pow_pos hq.pos 2),
    pow_two p, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ hp.pos] at hsum
  have e1 : p-1+1=p := by omega
  have e2 : q^2-1+1=q^2 := by have := pow_pos hq.pos 2; omega
  nlinarith [congrArg₂ (·*·) e1 e2]

end Shevelev

open Filter OMA.S_oeis_a185099

namespace Shevelev
private def box (p : ℕ) := (1024*p).sqrt

private theorem box_gap {p q : ℕ} (hq : q<p) (h : box p = box q) :
    16*(p-q)^2 ≤ q := by
  have h1 := Nat.lt_succ_sqrt' (1024*p)
  have h2 := Nat.sqrt_le' (1024*q)
  change 1024*p < (box p + 1)^2 at h1
  change (box q)^2 ≤ 1024*q at h2
  rw [h] at h1
  have he : p = q + (p-q) := by omega
  have hh : 128*(p-q) ≤ box q := by nlinarith only [h1,h2,he]
  have hs := Nat.pow_le_pow_left hh 2
  nlinarith only [hs,h2]

set_option maxHeartbeats 1000000 in
theorem close_primes (T : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ T<q ∧ q<p ∧ 16*(p-q)^2 ≤ q := by
  by_contra! hn
  let S := {p : ℕ | p.Prime ∧ T<p}
  have hinj : Function.Injective (fun p : S => box p.val) := by
    intro p q he
    apply Subtype.ext
    rcases lt_trichotomy p.val q.val with h|h|h
    · exact False.elim ((not_lt_of_ge (box_gap h he.symm)) (hn q p q.property.1 p.property.1 p.property.2 h))
    · exact h
    · exact False.elim ((not_lt_of_ge (box_gap h he)) (hn p q p.property.1 q.property.1 q.property.2 h))
  have ht : Summable (fun j : ℕ => (1:ℝ)/(j:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  have hs : Summable (fun p : S => 1024*((1:ℝ)/(box p.val:ℝ)^2)) := (ht.mul_left 1024).comp_injective hinj
  have hsum : Summable (fun p : S => (1:ℝ)/(p.val:ℝ)) := by
    apply Summable.of_nonneg_of_le (fun p => by positivity) _ hs
    intro p
    have hp : 0 < p.val := p.property.1.pos
    have hb : 1 ≤ box p.val := Nat.le_sqrt.mpr (by omega)
    have hp' : 0 < (p.val:ℝ) := by exact_mod_cast hp
    have hb' : 0 < (box p.val:ℝ) := by exact_mod_cast hb
    have hh := Nat.sqrt_le' (1024*p.val)
    change (box p.val)^2 ≤ 1024*p.val at hh
    have hh' : (box p.val:ℝ)^2 ≤ 1024*(p.val:ℝ) := by exact_mod_cast hh
    field_simp
    linarith
  apply not_summable_one_div_on_primes
  apply ((summable_subtype_iff_indicator (f:=fun n : ℕ => (1:ℝ)/n) (s:=S)).mp hsum).congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop T] with n hn'
  by_cases h : n.Prime <;> simp [S,Set.indicator,h,hn']

set_option maxHeartbeats 800000 in
theorem of_atom_formulas
    (phi : ∀ {p q : ℕ}, p.Prime → q.Prime → q<p → p<q^2 →
      iphi (p*q^2)=(p-1)*(q^2-1)+q^2/p)
    (sigma : ∀ {p q : ℕ}, p.Prime → q.Prime → q<p →
      isigma (p*q^2)=(p+1)*(q^2+1)) :
    {k : ℕ | 2 ≤ k ∧ k^2 < A185079 k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro T
  obtain ⟨p,q,hp,hq,hT,hqp,hg⟩ := close_primes (max T 16)
  let g := p-q
  let s := q-g
  have hpq : p=q+g := by dsimp [g]; omega
  have hgp : 1≤g := by dsimp [g]; omega
  change 16*g^2≤q at hg
  have hgq : g≤q := by nlinarith [Nat.mul_le_mul_left g hgp]
  have hqs : q=s+g := by dsimp [s]; omega
  have hqge : 17≤q := by omega
  have hY : p<q^2 := by nlinarith [Nat.mul_le_mul_left q hqge]
  have hr : q^2=s*p+g^2 := by rw [hpq,hqs]; ring
  have hd : q^2/p=s := Nat.div_eq_of_lt_le (by omega) (by nlinarith only [hr,hg,hpq,hgp])
  have hh : g^2+4 ≤ s := by nlinarith [Nat.mul_le_mul_left g hgp]
  have h4 : p^2 ≤ 4*q^2 := by
    have h := Nat.pow_le_pow_left (show p ≤ 2*q by omega) 2
    nlinarith only [h]
  have hk := Nat.mul_le_mul_left (q^2) hh
  have hp_le_k : p ≤ p*q^2 := by simpa using Nat.mul_le_mul_left p (show 1≤q^2 by omega)
  refine ⟨p*q^2, ⟨by omega, ?_⟩, ?_⟩
  · unfold A185079
    rw [phi hp hq hqp hY, sigma hp hq hqp,hd]
    have hp1 := hp.one_le
    have hq1 : 1 ≤ q^2 := by omega
    zify [hp1,hq1] at hk h4 hr ⊢
    nlinarith only [hk,h4,congrArg (fun z : ℤ => z*(q:ℤ)^2) hr,
      mul_nonneg (show 0≤(s:ℤ) by positivity) (show 0≤(p:ℤ)+1 by positivity)]
  · omega
end Shevelev

theorem OMA.solution : type_of% @OMA.S_oeis_a185099.main :=
  Shevelev.of_atom_formulas Shevelev.iphi_atoms Shevelev.isigma_atoms
