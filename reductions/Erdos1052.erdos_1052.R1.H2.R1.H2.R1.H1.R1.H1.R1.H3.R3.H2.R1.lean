import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R3.H2
-- Credit: @cbastean

/-! The valuation argument generalizes the base-two Fermat-quotient computation of
    @cbastean's PR 48454 to arbitrary component suppliers in PR 41552.
    The desk's note 220976 had already identified an order restriction modulo r². -/
namespace SquareSupplier

theorem valuation {b e r : ℕ} (hb : 1 < b) (he : 0 < e) (hr : r.Prime) (hro : r ≠ 2)
    (hs : r ∣ b^e+1) :
    (b^e+1).factorization r = (b^(r-1)-1).factorization r + e.factorization r := by
  let : Fact r.Prime := ⟨hr⟩
  have hodd := hr.odd_of_ne_two hro
  have hcop : Nat.Coprime b r := (hr.coprime_iff_not_dvd.mpr fun h =>
    hr.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self b he.ne'))).mp hs)).symm
  have hflt : r ∣ b^(r-1)-1 := by
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hr] at h
    exact h.symm.dvd'
  have hbig : 1 < b^(r-1) := Nat.one_lt_pow (by have := hr.two_le; omega) hb
  have h1 := padicValNat.pow_sub_pow (x:=b^(r-1)) (y:=1) hodd hbig hflt
    (hr.coprime_iff_not_dvd.mp (hcop.symm.pow_right _)) he.ne'
  simp only [one_pow] at h1
  let x := b^e
  have hx : 1 < x := Nat.one_lt_pow he.ne' hb
  obtain ⟨j,hj⟩ := hr.even_sub_one hro
  have hjr : ¬ r ∣ j := by
    intro hd
    have hjpos : 0 < j := by have := hr.two_le; omega
    have := Nat.le_of_dvd hjpos hd
    omega
  have hdif : x^2-1 = (x+1)*(x-1) := by
    simpa [Nat.mul_comm] using Nat.pow_two_sub_pow_two x 1
  have hpq : r ∣ x^2-1 := by rw [hdif]; exact dvd_mul_of_dvd_left hs _
  have hx2 : 1 < x^2 := one_lt_pow₀ hx (by decide)
  have hpcop : Nat.Coprime r (x^2) := (hcop.symm.pow_right e).pow_right 2
  have h2 := padicValNat.pow_sub_pow (x:=x^2) (y:=1) hodd hx2 hpq
    (hr.coprime_iff_not_dvd.mp hpcop) (show j ≠ 0 by have := hr.two_le; omega)
  have hshift : ¬ r ∣ x-1 := by
    intro hd
    have h2r : r ∣ 2 := by
      have heq : (x+1) - (x-1) = 2 := by omega
      rw [←heq]
      exact Nat.dvd_sub hs hd
    exact hro ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2r)
  rw [one_pow,hdif,padicValNat.mul (Nat.succ_ne_zero _) (by omega),
    padicValNat.eq_zero_of_not_dvd hshift,padicValNat.eq_zero_of_not_dvd hjr,add_zero,add_zero] at h2
  have hsame : ((x^2)^j) = (b^(r-1))^e := by
    dsimp [x]
    simp only [←pow_mul,hj]
    congr 1
    ring
  rw [hsame] at h2
  simpa only [Nat.factorization_def _ hr] using h2.symm.trans h1

theorem square_iff {b e r : ℕ} (hb : 1 < b) (he : 0 < e) (hr : r.Prime) (hro : r ≠ 2)
    (hs : r ∣ b^e+1) :
    r^2 ∣ b^e+1 ↔ r ∣ e ∨ r^2 ∣ b^(r-1)-1 := by
  have v := valuation hb he hr hro hs
  have bpos : 1 < b^(r-1) := Nat.one_lt_pow (by have := hr.two_le; omega) hb
  have hc : Nat.Coprime b r := (hr.coprime_iff_not_dvd.mpr fun h =>
    hr.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self b he.ne'))).mp hs)).symm
  have hv : r ∣ b^(r-1)-1 := by
    have h := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hr] at h
    exact h.symm.dvd'
  have v0 := hr.factorization_pos_of_dvd (show b^(r-1)-1 ≠ 0 by omega) hv
  rw [hr.pow_dvd_iff_le_factorization (show b^e+1 ≠ 0 from Nat.succ_ne_zero _),
    hr.pow_dvd_iff_le_factorization (show b^(r-1)-1 ≠ 0 by omega),hr.dvd_iff_one_le_factorization he.ne']
  have := hr.two_le
  omega

/-- In each unit residue class modulo r, raising to r yields its canonical lift modulo r². -/
theorem lift_pow {b r : ℕ} (hr : r.Prime) (hro : r ≠ 2) (hn : ¬r ∣ b) :
    b^r ≡ (b%r)^r [MOD r^2] := by
  by_cases hb : b < r
  · rw [Nat.mod_eq_of_lt hb]
  let : Fact r.Prime := ⟨hr⟩
  have hd : r ∣ b - b%r := by
    have h := Nat.mod_add_div b r
    exact ⟨b/r,by omega⟩
  have hlt : b%r < b := (Nat.mod_lt b hr.pos).trans_le (by omega)
  have hv := padicValNat.pow_sub_pow (x:=b) (y:=b%r) (hr.odd_of_ne_two hro)
    hlt hd hn hr.ne_zero
  have hp := hr.factorization_pos_of_dvd (Nat.sub_ne_zero_of_lt hlt) hd
  have hpos : (b%r)^r < b^r := Nat.pow_lt_pow_left hlt hr.ne_zero
  have hbig : r^2 ∣ b^r-(b%r)^r := by
    apply (hr.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hpos)).mpr
    rw [← Nat.factorization_def _ hr,← Nat.factorization_def _ hr,
      ← Nat.factorization_def _ hr,hr.factorization_self] at hv
    omega
  exact (Nat.modEq_iff_dvd' hpos.le).mpr hbig |>.symm

theorem wieferich_iff_lift {b r : ℕ} (hb : 1 < b) (hr : r.Prime) (hro : r ≠ 2) (hn : ¬ r ∣ b) :
    r^2 ∣ b^(r-1)-1 ↔ b ≡ (b%r)^r [MOD r^2] := by
  have hge : 1 ≤ b^(r-1) := Nat.one_le_pow _ _ (by omega)
  have hpow : b^r = b*b^(r-1) := by
    nth_rewrite 1 [show r = (r-1)+1 by have := hr.two_le; omega]
    rw [pow_succ']
  have hcop := (hr.coprime_iff_not_dvd.mpr hn).pow_left 2
  have hdiff : b^r-b = b*(b^(r-1)-1) := by rw [hpow,Nat.mul_sub,Nat.mul_one]
  have hble : b ≤ b^r := Nat.le_self_pow hr.ne_zero _
  have lift := lift_pow hr hro hn
  constructor
  · intro h
    apply Nat.ModEq.trans _ lift
    apply (Nat.modEq_iff_dvd' hble).mpr
    rw [hdiff]
    exact h.mul_left _
  · intro h
    have hh := (Nat.modEq_iff_dvd' hble).mp (h.trans lift.symm)
    rw [hdiff] at hh
    exact hcop.dvd_of_dvd_mul_left hh

end SquareSupplier

namespace SquareSupplier

private lemma growth {x k : ℕ} (hx : 2 ≤ x) (hk : 3 ≤ k)
    (hbase : 3 ≤ x ∨ 4 ≤ k) : k * (x + 1) < x ^ k + 1 := by
  have step (i : ℕ) (hi : 3 ≤ i) (h : i * (x+1) < x^i+1) :
      (i+1)*(x+1) < x^(i+1)+1 := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul (show 1 ≤ i by omega) (show 0 ≤ x+1 by omega),
      Nat.mul_le_mul (show i*(x+1) ≤ x^i by omega) hx]
  rcases hbase with hx3 | hk4
  · induction k, hk using Nat.le_induction with
    | base => nlinarith [show 9 ≤ x*x from Nat.mul_le_mul hx3 hx3,
        show 9*x ≤ (x*x)*x from Nat.mul_le_mul_right x (Nat.mul_le_mul hx3 hx3)]
    | succ i hi ih => exact step i hi ih
  · induction k, hk4 using Nat.le_induction with
    | base => nlinarith [show 8*x ≤ (x*x*x)*x from
        Nat.mul_le_mul_right x (Nat.mul_le_mul (Nat.mul_le_mul hx hx) hx)]
    | succ i hi ih => exact step i (by omega) (ih (by omega))

private theorem odd_quotient {x : ℕ} (hx : Odd x) (k : ℕ) :
    ∃ Q : ℕ, Odd Q ∧ x^(2*k+1)+1 = (x+1)*Q := by
  induction k with
  | zero => exact ⟨1,odd_one,by simp⟩
  | succ k ih =>
    obtain ⟨Q,hQ,he⟩ := ih
    have hx1 : Even (x-1) := by
      obtain ⟨j,hj⟩ := hx
      exact ⟨j,by omega⟩
    refine ⟨Q+x^(2*k+1)*(x-1),hQ.add_even (hx1.mul_left _),?_⟩
    have hxpos := hx.pos
    have hh : 2*(k+1)+1 = (2*k+1)+2 := by omega
    rw [hh,pow_add]
    nlinarith [Nat.mul_sub_left_distrib x x 1, Nat.sub_add_cancel (show 1 ≤ x by omega),
      congrArg (fun z : ℕ => x^(2*k+1)*z) (Nat.sub_add_cancel (show 1 ≤ x by omega)),
      congrArg (fun z : ℕ => x^(2*k+1)*x*z) (Nat.sub_add_cancel (show 1 ≤ x by omega))]

theorem fresh {x p : ℕ} (hx : 2 ≤ x) (he : Odd x) (hp : p.Prime)
    (hodd : Odd p) (hbase : 3 ≤ x ∨ 4 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x^p+1 ∧ ¬ q ∣ x+1 := by
  obtain ⟨k,hk⟩ := hodd
  obtain ⟨Q,hQodd,hQ⟩ := odd_quotient he k
  have hpk : p = 2*k+1 := by omega
  rw [←hpk] at hQ
  have hodd : Odd p := ⟨k,hk⟩
  have hQ0 : Q ≠ 0 := by intro h; simp [h] at hQ
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨k,hk⟩ := hodd; omega
  have hg := growth hx hp3 hbase
  by_contra! hall
  have hdiv : Q ∣ p := by
    apply (Nat.factorization_le_iff_dvd hQ0 hp.ne_zero).mp
    intro q
    by_cases hq : q.Prime <;> try simp [Nat.factorization_eq_zero_of_not_prime _ hq]
    by_cases hqQ : q ∣ Q <;> try simp [Nat.factorization_eq_zero_of_not_dvd hqQ]
    have hqN : q ∣ x^p+1 := hQ ▸ hqQ.mul_left _
    have hqA := hall q hq hqN
    have hqx : ¬ q ∣ x := by
      intro h
      have hdiv : q ∣ 1 := (Nat.dvd_add_iff_right h).mpr hqA
      exact hq.not_dvd_one hdiv
    have : Fact q.Prime := ⟨hq⟩
    have hqOdd := hq.odd_of_ne_two (by rintro rfl; exact hQodd.not_two_dvd_nat hqQ)
    have hv := padicValNat.pow_add_pow hqOdd hqA hqx hodd
    simp only [one_pow] at hv
    rw [← Nat.factorization_def _ hq, ← Nat.factorization_def _ hq,
      ← Nat.factorization_def _ hq, hQ, Nat.factorization_mul (by omega) hQ0,
      Finsupp.add_apply] at hv
    omega
  have := Nat.le_of_dvd hp.pos hdiv
  nlinarith [Nat.mul_le_mul_left (x+1) this]

theorem primitive_layer {b p j : ℕ} (hb : 2 ≤ b) (he : Odd b) (hp : p.Prime)
    (hodd : Odd p) (hbase : 3 ≤ b^(p^j) ∨ 4 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b^(p^(j+1))+1 ∧
      orderOf (-(b : ZMod q)) = p^(j+1) ∧ p^(j+1) ∣ q-1 := by
  have hj : p^j ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hx : 2 ≤ b^(p^j) := by
    exact (show 2 ≤ b by omega).trans (Nat.le_self_pow hj b)
  obtain ⟨q,hq,hnew,hold⟩ := fresh hx he.pow hp hodd hbase
  rw [← pow_mul, ← pow_succ] at hnew
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hh {k : ℕ} (hk : Odd k) : q ∣ b^k + 1 ↔ (-(b : ZMod q))^k = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, hk.neg_pow]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  have h1 := (hh hodd.pow).mp hnew
  have h0 := (hh hodd.pow).not.mp hold
  have H := orderOf_eq_prime_pow h0 h1
  have hnz : -(b : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at h1
    exact zero_ne_one h1
  exact ⟨q,hq,hnew,H,H ▸ ZMod.orderOf_dvd_card_sub_one hnz⟩

/-- If r^k divides a supplier exponent, k distinct primes from that component reach
    successively deeper classes 1 modulo powers of r. -/
theorem tower {p e r : ℕ} (hp : p.Prime) (hpo : Odd p) (he : 0 < e)
    (hr : r.Prime) (hro : Odd r) :
    ∃ f : Fin (e.factorization r) → ℕ, Function.Injective f ∧ ∀ j,
      (f j).Prime ∧ f j ∣ p^e+1 ∧ r^(j.val+1) ∣ f j-1 ∧ f j ≠ p ∧ f j ≠ r ∧ f j ≠ 2 := by
  let k := e.factorization r
  let m := ordCompl[r] e
  let b := p^m
  have hm : 0 < m := Nat.ordCompl_pos r he.ne'
  have hbp : 3 ≤ b := (show 3 ≤ p by have := hp.two_le; have := hpo.ne_two_of_dvd_nat (dvd_refl p); omega).trans
    (Nat.le_self_pow hm.ne' p)
  have ho : Odd b := hpo.pow
  have hbpow : b^(r^k) = p^e := by
    dsimp [b,m,k]
    rw [←pow_mul,Nat.mul_comm (ordCompl[r] e),Nat.ordProj_mul_ordCompl_eq_self]
  have layer (j : Fin k) : ∃ q : ℕ, q.Prime ∧ q ∣ b^(r^(j.val+1))+1 ∧
      orderOf (-(b : ZMod q)) = r^(j.val+1) ∧ r^(j.val+1) ∣ q-1 := by
    exact primitive_layer (by omega) ho hr hro
      (Or.inl (hbp.trans (Nat.le_self_pow (pow_ne_zero _ hr.ne_zero) b)))
  choose f hf hd hord hcong using layer
  refine ⟨f,?_,?_⟩
  · intro i j hij
    have h := hord i
    rw [hij,hord j] at h
    have e := (pow_right_injective₀ hr.pos hr.ne_one) h
    apply Fin.ext
    omega
  · intro j
    have hit : j.val+1 ≤ k := j.isLt
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hit
    have hsm : b^(r^(j.val+1))+1 ∣ b^(r^k)+1 := by
      rw [hl,pow_add r (j.val+1) l,pow_mul b (r^(j.val+1)) (r^l)]
      simpa only [one_pow] using (show Odd (r^l) from hro.pow).nat_add_dvd_pow_add_pow (b^(r^(j.val+1))) 1
    rw [hbpow] at hsm
    have hroot := (hd j).trans hsm
    have hq := hf j
    have qpos : 0 < f j-1 := by have := hq.two_le; omega
    have hrl := (dvd_pow_self r (Nat.succ_ne_zero _)).trans (hcong j)
    have ht := Nat.le_of_dvd qpos hrl
    refine ⟨hq,hroot,hcong j,?_,by omega,by have := hr.two_le; omega⟩
    rintro h
    rw [h] at hroot
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p he.ne')).mp hroot)

theorem bound_simple_witnesses {n p r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) (hrS : r ∈ S)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpr : p ≠ r)
    (hrd : r ∣ n.factorization p) (hcard : S.card ≤ 20) :
    (n.factorization p).factorization r ≤
      (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1 ∧
        r ∣ q-1 ∧ q ∣ p^(n.factorization p)+1)).card + 18 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨hr,hr2,_⟩ := (hS r).mp hrS
  have he := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have er := (Nat.le_of_dvd he hrd).trans' hr.two_le
  have hpS := (hS p).mpr ⟨pp,hp2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr er⟩
  obtain ⟨f,inj,hf⟩ := tower pp (pp.odd_of_ne_two hp2) he hr (hr.odd_of_ne_two hr2)
  let T := Finset.univ.image f
  have hT : T.card = (n.factorization p).factorization r := by
    dsimp only [T]
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have sup : (1+p^n.factorization p) ∣ 2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) hp
  have props {q : ℕ} (h : q ∈ T) : q ∈ n.primeFactors ∧ q ≠ p ∧ q ≠ r ∧ q ≠ 2 ∧ r ∣ q-1 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hq,hd,hcon,hqp,hqr,hq2⟩ := hf j
    have hd2 : f j ∣ 2*n := (by simpa only [Nat.add_comm] using hd : f j ∣ 1+p^(n.factorization p)) |>.trans sup
    have hnd : ¬ f j ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp hd2).resolve_left hnd,hn.2.ne'⟩,
      hqp,hqr,hq2,(dvd_pow_self r (Nat.succ_ne_zero _)).trans hcon⟩
  have hsimp : T.filter (fun q => n.factorization q = 1) ⊆
      n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1 ∧
        r ∣ q-1 ∧ q ∣ p^(n.factorization p)+1) := by
    intro q hq
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hq
    obtain ⟨hnm,_,_,hq2,hcon⟩ := props hm
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_filter.mpr ⟨hnm,hq2,hv,hcon,(hf j).2.1⟩
  have hrep : T.filter (fun q => ¬ n.factorization q = 1) ⊆ (S.erase p).erase r := by
    intro q hq
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hq
    obtain ⟨hnm,hqp,hqr,hq2,_⟩ := props hm
    have hprime := Nat.prime_of_mem_primeFactors hnm
    have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hnm)
    exact Finset.mem_erase.mpr ⟨hqr,Finset.mem_erase.mpr ⟨hqp,(hS q).mpr
      ⟨hprime,hq2,(hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩⟩⟩
  have hc := Finset.card_filter_add_card_filter_not (s:=T) (fun q => n.factorization q = 1)
  have hl := Finset.card_le_card hsimp
  have hh := Finset.card_le_card hrep
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpr.symm,hrS⟩),Finset.card_erase_of_mem hpS] at hh
  omega

/-- The precise square criterion identifies the residual congruence if exponent lifting
    is absent. It also gives a finite, computable residue test for each fixed r. -/
theorem square_iff_exponent_or_lift {p e r : ℕ} (hp : p.Prime) (he : 0 < e)
    (hr : r.Prime) (hr2 : r ≠ 2) (hpne : p ≠ r) (hs : r ∣ p^e+1) :
    r^2 ∣ p^e+1 ↔ r ∣ e ∨ p ≡ (p%r)^r [MOD r^2] := by
  rw [square_iff hp.one_lt he hr hr2 hs,wieferich_iff_lift hp.one_lt hr hr2
    (fun h => hpne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm)]

theorem actual_dichotomy {n p r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) (hrS : r ∈ S)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpr : p ≠ r)
    (hsq : r^2 ∣ p^(n.factorization p)+1) (hcard : S.card ≤ 20) :
    p ≡ (p%r)^r [MOD r^2] ∨
    (r ∣ n.factorization p ∧ p ∈ S ∧ (n.factorization p).factorization r ≤
      (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1 ∧
        r ∣ q-1 ∧ q ∣ p^(n.factorization p)+1)).card + 18) := by
  obtain ⟨hr,hr2,_⟩ := (hS r).mp hrS
  have pp := Nat.prime_of_mem_primeFactors hp
  have he := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hs := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hsq
  rcases (square_iff_exponent_or_lift pp he hr hr2 hpr hs).mp hsq with h | h
  · have er := hr.two_le.trans (Nat.le_of_dvd he h)
    exact Or.inr ⟨h,(hS p).mpr ⟨pp,hp2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr er⟩,
      bound_simple_witnesses hn hS hrS hp hp2 hpr h hcard⟩
  · exact Or.inl h

end SquareSupplier

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1

/-- A supplier in the canonical lift residue, with the exponent coprime to r. -/
def H1 : Prop :=
  ∀ r : Fin 280000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    (¬r.val ∣ 2^(padicValNat 2 n)+1) →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r.val ∧ r.val ∣ p^n.factorization p+1 ∧
      ¬ r.val ∣ n.factorization p ∧ p ≡ (p%r.val)^r.val [MOD r.val^2]) →
    padicValNat 2 n ≤ A

/-- A repeated supplier with r in its exponent and a tower of new primes. -/
def H2 : Prop :=
  ∀ r : Fin 280000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    (¬r.val ∣ 2^(padicValNat 2 n)+1) →
    (∃ p ∈ S, p ≠ r.val ∧ r.val ∣ p^n.factorization p+1 ∧ r.val ∣ n.factorization p ∧
      (n.factorization p).factorization r.val ≤ (n.primeFactors.filter
        (fun q => q ≠ 2 ∧ n.factorization q = 1 ∧ r.val ∣ q-1 ∧ q ∣ p^(n.factorization p)+1)).card + 18 ∧
      ∃ f : Fin ((n.factorization p).factorization r.val) → ℕ, Function.Injective f ∧ ∀ j,
        (f j).Prime ∧ f j ∣ p^n.factorization p+1 ∧ r.val^(j.val+1) ∣ f j-1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3.H2 := by
  intro hfirst hsecond r
  obtain ⟨A,hA⟩ := hfirst r
  obtain ⟨B,hB⟩ := hsecond r
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hsep hupper ha4 h3 h5 h7 h19 hall ha16 h64 h31 hsmall h223 h991 h1783 ha48 hlower hcard hrS hno hex
  obtain ⟨p,hp,hp2,hpr,hsq⟩ := hex
  obtain ⟨hr,hr2,_⟩ := (hS r.val).mp hrS
  have pp := Nat.prime_of_mem_primeFactors hp
  have he := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hs := (dvd_pow_self r.val (by decide : 2 ≠ 0)).trans hsq
  by_cases hdiv : r.val ∣ n.factorization p
  · have er := hr.two_le.trans (Nat.le_of_dvd he hdiv)
    have hpS := (hS p).mpr ⟨pp,hp2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr er⟩
    have hc := SquareSupplier.bound_simple_witnesses hn hS hrS hp hp2 hpr hdiv hcard
    obtain ⟨f,inj,hf⟩ := SquareSupplier.tower pp (pp.odd_of_ne_two hp2) he hr (hr.odd_of_ne_two hr2)
    apply (le_max_right A B).trans'
    apply hB n hn hns S hS hsep hupper ha4 h3 h5 h7 h19 hall ha16 h64 h31 hsmall h223 h991 h1783 ha48 hlower hcard hrS hno
    exact ⟨p,hpS,hpr,hs,hdiv,hc,f,inj,fun j => ⟨(hf j).1,(hf j).2.1,(hf j).2.2.1⟩⟩
  · have hcase := (SquareSupplier.square_iff_exponent_or_lift pp he hr hr2 hpr hs).mp hsq
    apply (le_max_left A B).trans'
    exact hA n hn hns S hS hsep hupper ha4 h3 h5 h7 h19 hall ha16 h64 h31 hsmall h223 h991 h1783 ha48 hlower hcard hrS hno ⟨p,hp,hp2,hpr,hs,hdiv,hcase.resolve_left hdiv⟩

theorem converse (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3.H2) : H1 ∧ H2 := by
  constructor
  · intro r
    obtain ⟨A,hA⟩ := h r
    refine ⟨A,?_⟩
    intro n hn hns S hS hsep hupper ha4 h3 h5 h7 h19 hall ha16 h64 h31 hsmall h223 h991 h1783 ha48 hlower hcard hrS hno hex
    obtain ⟨p,hp,hp2,hpr,hs,_,hlift⟩ := hex
    obtain ⟨hr,hr2,_⟩ := (hS r.val).mp hrS
    have pp := Nat.prime_of_mem_primeFactors hp
    have he := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    apply hA n hn hns S hS hsep hupper ha4 h3 h5 h7 h19 hall ha16 h64 h31 hsmall h223 h991 h1783 ha48 hlower hcard hrS hno
    exact ⟨p,hp,hp2,hpr,(SquareSupplier.square_iff_exponent_or_lift pp he hr hr2 hpr hs).mpr (Or.inr hlift)⟩
  · intro r
    obtain ⟨A,hA⟩ := h r
    refine ⟨A,?_⟩
    intro n hn hns S hS hsep hupper ha4 h3 h5 h7 h19 hall ha16 h64 h31 hsmall h223 h991 h1783 ha48 hlower hcard hrS hno hex
    obtain ⟨p,hpS,hpr,hs,hdiv,_,_⟩ := hex
    obtain ⟨hr,hr2,_⟩ := (hS r.val).mp hrS
    obtain ⟨pp,hp2,hsq⟩ := (hS p).mp hpS
    have hpn := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
    have hp := Nat.mem_primeFactors.mpr ⟨pp,hpn,hn.2.ne'⟩
    have he := pp.factorization_pos_of_dvd hn.2.ne' hpn
    apply hA n hn hns S hS hsep hupper ha4 h3 h5 h7 h19 hall ha16 h64 h31 hsmall h223 h991 h1783 ha48 hlower hcard hrS hno
    exact ⟨p,hp,hp2,hpr,(SquareSupplier.square_iff_exponent_or_lift pp he hr hr2 hpr hs).mpr (Or.inl hdiv)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1
