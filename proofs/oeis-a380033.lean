import OMAStatements.S_oeis_a380033

-- Problem: oeis-a380033
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a380033.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A380033
open OMA.S_oeis_a380033

theorem eligible {n p q : ℕ} (hn : 0 < n) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) (hd : p^2 ∣ n) (hdq : q ∣ n) : InA126706 n := by
  have hd' : p ∣ n := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd
  refine ⟨hn, fun h => Nat.squarefree_iff_prime_squarefree.mp h p hp (by simpa [pow_two] using hd), ?_⟩
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le (hp.two_le.trans (Nat.le_of_dvd hn hd'))).2
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd', hn.ne'⟩,
    q, Nat.mem_primeFactors.mpr ⟨hq, hdq, hn.ne'⟩, hne⟩

theorem scoreTest {k d : ℕ} (hk : k ≠ 0) (hd : d ∣ k) :
    (d < k/d ∧ 1 < Nat.gcd d (k/d) ∧ d ∣ k/d ∧ ¬ rad (k/d) ∣ d) ↔
      d^2 ∣ k ∧ d ≠ 1 ∧ ¬ rad k ∣ d := by
  have hz : d ≠ 0 := ne_zero_of_dvd_ne_zero hk hd
  have he : k/d * d = k := Nat.div_mul_cancel hd
  have hc : k/d ≠ 0 := by intro h; rw [h,zero_mul] at he; exact hk he.symm
  have hdvd : d ∣ k/d ↔ d^2 ∣ k := by
    simpa [pow_two] using (Nat.dvd_div_iff_mul_dvd hd : d ∣ k/d ↔ _)
  have hr (h : d ∣ k/d) : rad k = rad (k/d) := by
    unfold rad
    have hpf : k.primeFactors = (k/d).primeFactors := by
      calc
        k.primeFactors = (k/d * d).primeFactors := congrArg Nat.primeFactors he.symm
        _ = _ := by rw [Nat.primeFactors_mul hc hz, Finset.union_eq_left.mpr (Nat.primeFactors_mono h hc)]
    rw [hpf]
  constructor
  · rintro ⟨_, hg, h, hr'⟩
    rw [Nat.gcd_eq_left h] at hg
    exact ⟨hdvd.mp h, by omega, (hr h).symm ▸ hr'⟩
  · rintro ⟨h2, h1, hrad⟩
    have h := hdvd.mpr h2
    rw [hr h] at hrad
    refine ⟨lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) h) ?_, ?_, h, hrad⟩
    · intro eq
      apply hrad
      exact (show rad (k/d) ∣ k/d from Nat.prod_primeFactors_dvd _).trans (dvd_of_eq eq.symm)
    · rw [Nat.gcd_eq_left h]
      omega

theorem intervalCount {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (b.divisors.filter (a ∣ ·)).card = (Finset.Icc a.factorization b.factorization).card := by
  classical
  apply Finset.card_bij (fun d _ => d.factorization)
  · intro d hd
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hd
    have hdvd := Nat.dvd_of_mem_divisors h
    have hz := ne_zero_of_dvd_ne_zero hb hdvd
    exact Finset.mem_Icc.mpr ⟨(Nat.factorization_le_iff_dvd ha hz).mpr h',
      (Nat.factorization_le_iff_dvd hz hb).mpr hdvd⟩
  · intro d hd c hc heq
    apply Nat.eq_of_factorization_eq' _ _ heq
    · exact ne_zero_of_dvd_ne_zero hb (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
    · exact ne_zero_of_dvd_ne_zero hb (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hc).1)
  · intro g hg
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hg
    have hfac := Nat.factorization_prod_pow_eq_self_of_le_factorization hu
    have hdvd := (Nat.prod_pow_dvd_of_le_factorization hu)
    have hz := ne_zero_of_dvd_ne_zero hb hdvd
    refine ⟨_, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd,hb⟩, ?_⟩, hfac⟩
    exact (Nat.factorization_le_iff_dvd ha hz).mp (hfac.symm ▸ hl)

theorem scoreCount {k : ℕ} (hk : k ≠ 0) (hr : ¬ rad k ∣ 1) :
    f k + ((Nat.floorRoot 2 k).divisors.filter (rad k ∣ ·)).card + 1 =
      (Nat.floorRoot 2 k).divisors.card := by
  classical
  let D := (Nat.floorRoot 2 k).divisors
  have hz : Nat.floorRoot 2 k ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide,hk⟩
  have h1 : 1 ∈ D.filter (fun d => ¬ rad k ∣ d) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hz⟩, hr⟩
  have hset : k.divisors.filter (fun d => d < k/d ∧ 1 < Nat.gcd d (k/d) ∧ d ∣ k/d ∧ ¬ rad (k/d) ∣ d) =
      (D.filter (fun d => ¬ rad k ∣ d)).erase 1 := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_erase, D, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, h⟩
      obtain ⟨h2,hn,hr'⟩ := (scoreTest hk hd).mp h
      exact ⟨hn, ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp h2, hz⟩, hr'⟩
    · rintro ⟨hn,⟨hd,_⟩,hr'⟩
      have h2 := Nat.pow_dvd_iff_dvd_floorRoot.mpr hd
      have hd' : d ∣ k := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h2
      exact ⟨⟨hd',hk⟩, (scoreTest hk hd').mpr ⟨h2, hn, hr'⟩⟩
  unfold f
  rw [hset]
  have := Finset.card_erase_add_one h1
  have := Finset.card_filter_add_card_filter_not (s := D) (fun d => rad k ∣ d)
  change ((D.filter (fun d => ¬ rad k ∣ d)).erase 1).card + (D.filter (rad k ∣ ·)).card + 1 = D.card
  omega

noncomputable def packed (S : Finset ℕ) (e : ℕ → ℕ) : ℕ →₀ ℕ := ∑ p ∈ S, Finsupp.single p (e p)

theorem packed_apply (S : Finset ℕ) (e : ℕ → ℕ) (p : ℕ) :
    packed S e p = if p ∈ S then e p else 0 := by
  classical
  simp [packed, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

theorem facProd (S : Finset ℕ) (e : ℕ → ℕ) (hp : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p ^ e p).factorization = packed S e := by
  rw [Nat.factorization_prod (fun p h => pow_ne_zero _ (hp p h).ne_zero)]
  exact Finset.sum_congr rfl fun p h => (hp p h).factorization_pow

theorem packedCard (S : Finset ℕ) (a b : ℕ → ℕ) :
    (Finset.Icc (packed S a) (packed S b)).card = ∏ p ∈ S, (b p + 1 - a p) := by
  classical
  rw [Finsupp.card_Icc]
  let T := (packed S a).support ∪ (packed S b).support
  have sub : T ⊆ S := by
    intro p h
    by_contra hn
    simp [T, Finsupp.mem_support_iff, packed_apply, hn] at h
  calc
    _ = ∏ p ∈ T, (b p + 1 - a p) := Finset.prod_congr rfl fun p h => by
      simp [packed_apply, sub h, Nat.card_Icc]
    _ = _ := Finset.prod_subset sub fun p hp hn => by
      have h₁ : p ∉ (packed S a).support := fun h => hn (Finset.mem_union_left _ h)
      have h₂ : p ∉ (packed S b).support := fun h => hn (Finset.mem_union_right _ h)
      simp [Finsupp.mem_support_iff, packed_apply, hp] at h₁ h₂
      simp [h₁, h₂]

theorem score (S : Finset ℕ) (e : ℕ → ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (he : ∀ p ∈ S, 0 < e p) (hs : S.Nonempty) :
    f (∏ p ∈ S, p ^ e p) + (∏ p ∈ S, e p / 2) + 1 = ∏ p ∈ S, (e p / 2 + 1) := by
  classical
  let k := ∏ p ∈ S, p ^ e p
  have hk : k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h => pow_ne_zero _ (hp p h).ne_zero
  have hfac : k.factorization = packed S e := facProd S e hp
  have hS : k.primeFactors = S := by
    ext p
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac, packed_apply]
    by_cases h : p ∈ S <;> simp [h, (fun h => (he p h).ne')]
  have hr : rad k = ∏ p ∈ S, p ^ (1 : ℕ) := by simp [rad,hS]
  have hr0 : rad k ≠ 0 := ne_zero_of_dvd_ne_zero hk (Nat.prod_primeFactors_dvd k)
  have hr1 : ¬ rad k ∣ 1 := by
    obtain ⟨p,h⟩ := hs
    intro hd
    have hp' : p ∣ rad k := by
      change p ∣ ∏ x ∈ k.primeFactors, x
      rw [hS]
      exact Finset.dvd_prod_of_mem _ h
    exact (hp p h).ne_one (Nat.dvd_one.mp (hp'.trans hd))
  let b := Nat.floorRoot 2 k
  have hb : b ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide,hk⟩
  have bf : b.factorization = packed S (fun p => e p / 2) := by
    ext p
    simp [b, Nat.factorization_floorRoot, Finsupp.floorDiv_def, hfac, packed_apply]
    split <;> simp_all
  have rf : (rad k).factorization = packed S (fun _ => 1) := hr ▸ facProd S _ hp
  have zf : (1 : ℕ).factorization = packed S (fun _ => 0) := by
    ext p
    simp [packed_apply]
  have hpos := intervalCount hr0 hb
  rw [rf, bf, packedCard] at hpos
  have hall := intervalCount (a := 1) (by decide) hb
  rw [zf, bf, packedCard] at hall
  simp at hall hpos
  have hcount := scoreCount hk hr1
  change f k + _ + 1 = _
  change f k + (b.divisors.filter (rad k ∣ ·)).card + 1 = b.divisors.card at hcount
  rw [hpos, hall] at hcount
  exact hcount
  
theorem positive_iff {k : ℕ} : 0 < f k ↔ InA126706 k := by
  classical
  rw [f, Finset.card_pos]
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨hd,h⟩ := Finset.mem_filter.mp h
    obtain ⟨hd,hk⟩ := Nat.mem_divisors.mp hd
    obtain ⟨h2,h1,hR⟩ := (scoreTest hk hd).mp h
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
    have hdz := ne_zero_of_dvd_ne_zero hk hd
    rw [rad, Nat.prod_primeFactors_dvd_iff hdz] at hR
    obtain ⟨q,hq,hqd⟩ := Finset.not_subset.mp hR
    apply eligible (Nat.pos_of_ne_zero hk) hp (Nat.prime_of_mem_primeFactors hq)
      _ ((pow_dvd_pow_of_dvd hpd 2).trans h2) (Nat.dvd_of_mem_primeFactors hq)
    rintro rfl
    exact hqd (hp.mem_primeFactors hpd hdz)
  · rintro ⟨hk,hns,hnp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p,hp,hd⟩ := hns
    have hpd : p ∣ k := (dvd_mul_right p p).trans hd
    have hnt := (Nat.not_isPrimePow_iff_nontrivial_of_two_le
      (hp.two_le.trans (Nat.le_of_dvd hk hpd))).mp hnp
    obtain ⟨q,hq,hne⟩ := hnt.exists_ne p
    refine ⟨p,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpd,hk.ne'⟩,
      (scoreTest hk.ne' hpd).mpr ⟨by simpa [pow_two] using hd,hp.ne_one,?_⟩⟩⟩
    intro h
    have hdq := (Nat.prod_primeFactors_dvd_iff hp.ne_zero).mp h hq
    exact hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp
      (Nat.dvd_of_mem_primeFactors hdq))

theorem record_lt {k j : ℕ} (h : IsRecord k) (hlt : j < k) : f j < f k := by
  by_cases hj : 0 < f j
  · exact h.2 j hlt (positive_iff.mp hj)
  · have := positive_iff.mpr h.1
    omega

noncomputable def weight (n c : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (n.factorization p / 2 + c)

theorem weight_score {n : ℕ} (hn : 1 < n) : f n + weight n 0 + 1 = weight n 1 := by
  have h := score n.primeFactors n.factorization (fun _ => Nat.prime_of_mem_primeFactors)
    (fun p h => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (by rwa [Nat.support_factorization] : p ∈ n.factorization.support)))
    (Nat.nonempty_primeFactors.mpr hn)
  rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self (by omega)] at h
  simpa [weight] using h

theorem weight_step {p n a : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hd : ¬ p ∣ n)
    (ha : 0 < a) (c : ℕ) : weight (p^a*n) c = (a/2+c)*weight n c := by
  classical
  have hns : p ∉ n.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
  have hpf : (p ^ a * n).primeFactors = insert p n.primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hn, Nat.primeFactors_prime_pow ha.ne' hp]
    simp
  unfold weight
  rw [hpf, Finset.prod_insert hns, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hn,
    hp.factorization_pow]
  congr 1
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · apply Finset.prod_congr rfl
    intro r hr
    have hne : p ≠ r := fun h => hns (h ▸ hr)
    simp [hne]

theorem weight_single {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hd : ¬ p ∣ n) (c : ℕ) :
    weight (p*n) c = c * weight n c := by
  simpa using weight_step hp hn hd (by decide : 0 < 1) c

theorem split_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    ∃ b, 0 < b ∧ ¬ p ∣ b ∧ n = p^(n.factorization p) * b := by
  exact ⟨_, Nat.ordCompl_pos p hn, Nat.not_dvd_ordCompl hp hn, (Nat.ordProj_mul_ordCompl_eq_self n p).symm⟩

theorem odd_index {n : ℕ} (hn : n ≠ 0) (hs : ¬ IsSquare n) :
    ∃ p, p.Prime ∧ n.factorization p % 2 = 1 := by
  classical
  by_contra! h
  apply hs
  let t := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  refine ⟨t, ?_⟩
  rw [← sq, ← Nat.prod_factorization_pow_eq_self hn, Nat.prod_factorization_eq_prod_primeFactors]
  change _ = (∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)) ^ 2
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_mul]
  congr 1
  specialize h p (Nat.prime_of_mem_primeFactors hp)
  omega

theorem odd_is_one {k p : ℕ} (h : IsRecord k) (hp : p.Prime)
    (ho : k.factorization p % 2 = 1) : k.factorization p = 1 := by
  let a := k.factorization p / 2
  have he : k.factorization p = 2*a+1 := by dsimp [a]; omega
  by_contra hn
  have ha : 0 < a := by omega
  obtain ⟨b,hb,hd,hfac⟩ := split_prime h.1.1.ne' hp
  rw [he] at hfac
  let j := p^(2*a)*b
  have hj : 1 < j := by
    dsimp [j]
    have := one_lt_pow₀ hp.one_lt (by omega : 2*a ≠ 0)
    nlinarith
  have hjk : j < k := by
    rw [hfac]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega : 2*a < 2*a+1)) hb
  have hbad := record_lt h hjk
  have hkS := weight_score (by omega : 1 < k)
  have hjS := weight_score hj
  rw [hfac, weight_step hp hb.ne' hd (by omega), weight_step hp hb.ne' hd (by omega)] at hkS
  dsimp only [j] at hjS
  rw [weight_step hp hb.ne' hd (by omega), weight_step hp hb.ne' hd (by omega)] at hjS
  have hh : (2*a+1)/2 = (2*a)/2 := by omega
  rw [hh] at hkS
  rw [hfac] at hbad
  dsimp only [j] at hbad
  omega

theorem single_square {k : ℕ} (h : IsRecord k) (hs : ¬ IsSquare k) :
    ∃ q t : ℕ, q.Prime ∧ 0 < t ∧ ¬ q ∣ t ∧ k = q*t^2 := by
  obtain ⟨q,hq,ho⟩ := odd_index h.1.1.ne' hs
  obtain ⟨n,hn,hd,hk⟩ := split_prime h.1.1.ne' hq
  rw [odd_is_one h hq ho, pow_one] at hk
  suffices hnSq : IsSquare n by
    obtain ⟨t,ht⟩ := hnSq
    refine ⟨q,t,hq,?_,?_,?_⟩
    · by_contra! he
      have : t = 0 := by omega
      simp [ht,this] at hn
    · exact fun he => hd (ht ▸ dvd_mul_of_dvd_left he _)
    · simpa [sq,ht] using hk
  by_contra hns
  obtain ⟨p,hp,hodd⟩ := odd_index hn.ne' hns
  have hpdiv : p ∣ n := by
    apply (hp.dvd_iff_one_le_factorization hn.ne').mpr
    omega
  have hne : q ≠ p := fun he => hd (he ▸ hpdiv)
  have hff : k.factorization p = n.factorization p := by
    rw [hk, Nat.factorization_mul hq.ne_zero hn.ne', hq.factorization]
    simp [hne]
  have hp1 := odd_is_one h hp (hff ▸ hodd)
  obtain ⟨b,hb,hpb,hnfac⟩ := split_prime hn.ne' hp
  rw [← hff, hp1, pow_one] at hnfac
  have hqb : ¬ q ∣ b := fun dv => hd (hnfac ▸ dvd_mul_of_dvd_right dv _)
  have hbj : 1 < q * b := by nlinarith [hq.one_lt]
  have hlt : q*b < k := by
    rw [hk,hnfac]
    exact Nat.mul_lt_mul_of_pos_left (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hb) hq.pos
  have hbad := record_lt h hlt
  have hjS := weight_score hbj
  have hkS := weight_score (by omega : 1 < k)
  rw [hk, weight_single hq hn.ne' hd, weight_single hq hn.ne' hd,
    hnfac, weight_single hp hb.ne' hpb, weight_single hp hb.ne' hpb] at hkS
  rw [weight_single hq hb.ne' hqb, weight_single hq hb.ne' hqb] at hjS
  simp only [zero_mul,one_mul,add_zero] at hjS hkS
  rw [hk,hnfac] at hbad
  omega

theorem prime_support {q t : ℕ} (h : IsRecord (q*t^2)) (hq : q.Prime)
    (ht : 0 < t) (hd : ¬ q ∣ t) (p : ℕ) (hp : p.Prime) : p ∣ t ↔ p < q := by
  let n := t ^ 2
  have hn : 0 < n := pow_pos ht 2
  have hqn : ¬ q ∣ n := fun dv => hd (hq.dvd_of_dvd_pow dv)
  have hkn : 1 < q*n := by nlinarith [hq.one_lt]
  have hkS := weight_score hkn
  rw [weight_single hq hn.ne' hqn, weight_single hq hn.ne' hqn] at hkS
  simp only [zero_mul,one_mul,add_zero] at hkS
  constructor
  · intro hpdiv
    by_contra! hle
    have hne : p ≠ q := fun he => hd (he ▸ hpdiv)
    have hlt : q < p := by omega
    have hpn : 1 ≤ t.factorization p := (hp.dvd_iff_one_le_factorization ht.ne').mp hpdiv
    have hpow : n.factorization p = 2*t.factorization p := by simp [n, Nat.factorization_pow]
    obtain ⟨b,hb,hpb,hnfac⟩ := split_prime hn.ne' hp
    let a := n.factorization p
    change n = p^a*b at hnfac
    have ha : 2 ≤ a := by dsimp [a]; omega
    have hqb : ¬ q ∣ b := fun dv => hqn (hnfac ▸ dvd_mul_of_dvd_right dv _)
    have hpq : ¬ p ∣ q := fun dv => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp dv)
    have hpn' : ¬ p ∣ q^a*b := by
      intro hh
      rcases hp.dvd_mul.mp hh with hh | hh
      · exact hpq (hp.dvd_of_dvd_pow hh)
      · exact hpb hh
    have hsmall : p*(q^a*b) < q*n := by
      rw [hnfac]
      have hsucc : a = (a-1)+1 := by omega
      have hh : q^(a-1) < p^(a-1) := Nat.pow_lt_pow_left hlt (by omega)
      have hqa : q^a = q^(a-1)*q := by conv_lhs => rw [hsucc,pow_succ]
      have hpa : p^a = p^(a-1)*p := by conv_lhs => rw [hsucc,pow_succ]
      calc
        p*(q^a*b) = (p*q*b)*q^(a-1) := by rw [hqa]; ring
        _ < (p*q*b)*p^(a-1) := Nat.mul_lt_mul_of_pos_left hh (mul_pos (mul_pos hp.pos hq.pos) hb)
        _ = q*(p^a*b) := by rw [hpa]; ring
    have hs1 : 1 < p*(q^a*b) := by
      have hh : 1 ≤ q^a*b := mul_pos (pow_pos hq.pos a) hb
      exact hp.one_lt.trans_le (by simpa using Nat.mul_le_mul_left p hh)
    have hbad := record_lt h hsmall
    have hjS := weight_score hs1
    rw [weight_single hp (mul_ne_zero (pow_ne_zero _ hq.ne_zero) hb.ne') hpn',
      weight_single hp (mul_ne_zero (pow_ne_zero _ hq.ne_zero) hb.ne') hpn'] at hjS
    simp only [zero_mul,one_mul,add_zero] at hjS
    rw [weight_step hq hb.ne' hqb (by omega)] at hjS
    have hW : weight n 1 = (a/2+1)*weight b 1 := by
      conv_lhs => rw [hnfac]
      exact weight_step hp hb.ne' hpb (by omega) 1
    rw [hW] at hkS
    change f (p*(q^a*b)) < f (q*n) at hbad
    omega
  · intro hlt
    by_contra hpd
    have hpn : ¬ p ∣ n := fun dv => hpd (hp.dvd_of_dvd_pow dv)
    have hsmall := Nat.mul_lt_mul_of_pos_right hlt hn
    have hp1 : 1 < p*n := by nlinarith [hp.one_lt]
    have hjS := weight_score hp1
    rw [weight_single hp hn.ne' hpn, weight_single hp hn.ne' hpn] at hjS
    simp only [zero_mul,one_mul,add_zero] at hjS
    have hbad := record_lt h hsmall
    change f (p*n) < f (q*n) at hbad
    omega

theorem weight_mono (n : ℕ) : weight n 0 ≤ weight n 1 := by
  unfold weight
  exact Finset.prod_le_prod' fun p hp => by omega

end A380033

namespace A380033
open OMA.S_oeis_a380033

theorem score_144_180
    (score : ∀ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, Nat.Prime p) →
      (∀ p ∈ S, 0 < e p) → S.Nonempty →
      f (∏ p ∈ S, p ^ e p) + (∏ p ∈ S, e p / 2) + 1 = ∏ p ∈ S, (e p / 2 + 1)) :
    ¬ f 144 < f 180 := by
  have ha := score {2, 3} (fun p => if p = 2 then 4 else 2)
    (by simp; norm_num) (by intro p h; split <;> decide) (by simp)
  have hb := score {2, 3, 5} (fun p => if p = 5 then 1 else 2)
    (by simp; norm_num) (by intro p h; split <;> decide) (by simp)
  norm_num [Finset.prod_insert] at ha hb
  omega

theorem small_cases (record_lt : ∀ {k j : ℕ}, IsRecord k → j < k → f j < f k)
    (h180 : ¬ f 144 < f 180) {q t : ℕ} (hq : q.Prime) (ht : 0 < t) (hsmall : q < 7)
    (hs : ∀ p, p.Prime → (p ∣ t ↔ p < q)) (hr : IsRecord (q*t^2))
    (hexp : ∀ p, p.Prime → p ∣ t → q < p^2 → t.factorization p = 1)
    (hshift : q = 5 → ∀ a : ℕ, 4 ≤ a → t = 2^a*3 → False) :
    q*t^2 = 12 ∨ q*t^2 = 720 ∨ q*t^2 = 2880 := by
  classical
  have hfac : ∏ p ∈ t.primeFactors, p^t.factorization p = t := Nat.prod_factorization_pow_eq_self ht.ne'
  have hmem (p : ℕ) : p ∈ t.primeFactors ↔ p.Prime ∧ p < q := by
    rw [Nat.mem_primeFactors_of_ne_zero ht.ne']
    exact and_congr_right fun hp => hs p hp
  have qcases : q = 2 ∨ q = 3 ∨ q = 5 := by
    have := hq.two_le
    interval_cases q <;> norm_num at *
  rcases qcases with rfl | rfl | rfl
  · have hem : t.primeFactors = ∅ := by
      ext p
      rw [hmem]
      simp only [Finset.notMem_empty, iff_false]
      intro h
      exact (not_lt_of_ge h.1.two_le) h.2
    rw [hem, Finset.prod_empty] at hfac
    rw [← hfac] at hr
    norm_num at hr
    exact False.elim (hr.1.2.2 (show IsPrimePow 2 from Nat.prime_two.isPrimePow))
  · have he : t.primeFactors = {2} := by
      ext p
      rw [hmem, Finset.mem_singleton]
      constructor
      · rintro ⟨hp,hp'⟩
        have := hp.two_le
        omega
      · rintro rfl
        exact ⟨Nat.prime_two,by decide⟩
    have h2 := hexp 2 Nat.prime_two ((hs _ Nat.prime_two).mpr (by decide)) (by decide)
    rw [he,Finset.prod_singleton,h2,pow_one] at hfac
    rw [← hfac]
    decide
  · have he : t.primeFactors = {2,3} := by
      ext p
      rw [hmem,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hp,hp'⟩
        have := hp.two_le
        interval_cases p <;> norm_num at *
      · rintro (rfl | rfl) <;> norm_num
    have h3 := hexp 3 Nat.prime_three ((hs _ Nat.prime_three).mpr (by decide)) (by decide)
    rw [he,Finset.prod_insert (by decide),Finset.prod_singleton,h3,pow_one] at hfac
    let a := t.factorization 2
    change 2^a*3 = t at hfac
    have ha : 1 ≤ a := (Nat.prime_two.dvd_iff_one_le_factorization ht.ne').mp
      ((hs _ Nat.prime_two).mpr (by decide))
    have ha' : a < 4 := by
      by_contra! h
      exact hshift rfl a h hfac.symm
    have cases' : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases cases' with h1 | h2 | h3'
    · rw [h1] at hfac
      have hv : t = 6 := by omega
      rw [hv] at hr
      have hh := record_lt (j := 144) hr (by decide)
      exact False.elim (h180 hh)
    · rw [← hfac,h2]
      decide
    · rw [← hfac,h3']
      decide


end A380033

namespace A380033

open OMA.S_oeis_a380033

theorem primorial_records_of_score
    (score : ∀ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, Nat.Prime p) →
      (∀ p ∈ S, 0 < e p) → S.Nonempty →
      f (∏ p ∈ S, p ^ e p) + (∏ p ∈ S, e p / 2) + 1 =
        ∏ p ∈ S, (e p / 2 + 1))
    (eligible : ∀ {n p q : ℕ}, 0 < n → Nat.Prime p → Nat.Prime q → p ≠ q →
      p ^ 2 ∣ n → q ∣ n → InA126706 n)
    (m : ℕ) (rec : IsRecord (primorial m ^ 2)) :
    primorial m ^ 2 ∈ ({36, 900, 44100} : Finset ℕ) := by
  by_cases hm : m < 11
  · have no1 : ¬ IsRecord 1 := fun h => h.1.2.1 squarefree_one
    have no4 : ¬ IsRecord 4 := fun h =>
      h.1.2.2 ⟨2, 2, Nat.prime_two.prime, by decide, rfl⟩
    interval_cases m <;> first
      | decide
      | exact (no1 (by simpa using rec)).elim
      | exact (no4 (by simpa using rec)).elim
  let P := Nat.primesLE m
  let R := (P.erase 2).erase 11
  let B := ∏ p ∈ R, p
  have memP {p : ℕ} (hp : p.Prime) (h : p ≤ 11) : p ∈ P :=
    Nat.mem_primesLE.mpr ⟨by omega, hp⟩
  have twoP := memP Nat.prime_two (by decide)
  have elevenP : 11 ∈ P := memP (by decide) (by decide)
  have elevenE : 11 ∈ P.erase 2 := Finset.mem_erase.mpr ⟨by decide, elevenP⟩
  have threeR : 3 ∈ R := Finset.mem_erase.mpr ⟨by decide,
    Finset.mem_erase.mpr ⟨by decide, memP Nat.prime_three (by decide)⟩⟩
  have fiveR : 5 ∈ R := Finset.mem_erase.mpr ⟨by decide,
    Finset.mem_erase.mpr ⟨by decide, memP (by decide) (by decide)⟩⟩
  have r2 : 2 ∉ R := by simp [R]
  have r11 : 11 ∉ R := by simp [R]
  have i2 : 2 ∉ insert 11 R := by norm_num [r2]
  have splitP : P = insert 2 (insert 11 R) := by
    dsimp [R]
    rw [Finset.insert_erase elevenE, Finset.insert_erase twoP]
  have primeP : ∀ p ∈ P, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primesLE hp
  have primeR {p : ℕ} (hp : p ∈ R) : p.Prime :=
    primeP _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  have T : primorial m = 22 * B := by
    change (∏ p ∈ P, p) = 22 * B
    rw [splitP, Finset.prod_insert i2, Finset.prod_insert r11]
    dsimp [B]
    ring
  have cardP : P.card = R.card + 2 := by
    rw [splitP, Finset.card_insert_of_notMem i2, Finset.card_insert_of_notMem r11]
  have cardR : 2 ≤ R.card := by
    have hsub : ({3, 5} : Finset ℕ) ⊆ R := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact threeR
      · exact fiveR
    have h := Finset.card_le_card hsub
    norm_num at h
    exact h
  have four : 4 ≤ 2 ^ R.card := calc
    4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ R.card := Nat.pow_le_pow_right (by decide) cardR
  have posB : 0 < B := Finset.prod_pos fun p hp => (primeR hp).pos
  let E (p : ℕ) := if p = 2 then 8 else 2
  have rest (g : ℕ → ℕ → ℕ) :
      (∏ p ∈ R, g p (E p)) = ∏ p ∈ R, g p 2 := by
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hne : p ≠ 2 := by rintro rfl; exact r2 hp
    simp [E, hne]
  have J : (∏ p ∈ insert 2 R, p ^ E p) = (16 * B) ^ 2 := by
    rw [Finset.prod_insert r2, rest (fun p e => p ^ e), Finset.prod_pow]
    norm_num [E, B] <;> ring
  have prodE : (∏ p ∈ insert 2 R, E p / 2) = 4 := by
    rw [Finset.prod_insert r2, rest (fun _ e => e / 2)]
    norm_num [E]
  have prodE' : (∏ p ∈ insert 2 R, (E p / 2 + 1)) = 5 * 2 ^ R.card := by
    rw [Finset.prod_insert r2, rest (fun _ e => e / 2 + 1)]
    norm_num [E]
  have scoreJ := score (insert 2 R) E (by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact primeR hp) (by intro p _; dsimp [E]; split <;> decide)
    ⟨2, Finset.mem_insert_self ..⟩
  rw [J, prodE, prodE'] at scoreJ
  have scoreT := score P (fun _ => 2) primeP (by simp) ⟨2, twoP⟩
  rw [Finset.prod_pow] at scoreT
  change f (primorial m ^ 2) + _ + 1 = _ at scoreT
  norm_num [Finset.prod_const, cardP, pow_succ] at scoreT
  rw [← sq] at scoreT
  have ltT : (16 * B) ^ 2 < primorial m ^ 2 := by
    rw [T]
    have h := Nat.mul_lt_mul_of_pos_right (by decide : 16 < 22) posB
    exact Nat.pow_lt_pow_left h (by decide)
  have d4 : 2 ^ 2 ∣ (16 * B) ^ 2 := ⟨64 * B ^ 2, by ring⟩
  have d3B : 3 ∣ B := Finset.dvd_prod_of_mem (fun p : ℕ => p) threeR
  obtain ⟨b, hb⟩ := d3B
  have d3 : 3 ∣ (16 * B) ^ 2 := ⟨768 * b ^ 2, by rw [hb]; ring⟩
  have hrec := rec.2 _ ltT
    (eligible (by positivity) Nat.prime_two Nat.prime_three (by decide) d4 d3)
  omega

end A380033

namespace A380033

open OMA.S_oeis_a380033

structure RecordWeights where
  w : ℕ → ℕ → ℕ
  mono : ∀ n, w n 0 ≤ w n 1
  score : ∀ {n}, 1 < n → f n + w n 0 + 1 = w n 1
  step : ∀ {p n a : ℕ}, p.Prime → n ≠ 0 → ¬ p ∣ n → 0 < a → ∀ c,
    w (p ^ a * n) c = (a / 2 + c) * w n c
  strict : ∀ {k j : ℕ}, IsRecord k → j < k → f j < f k

namespace RecordWeights

theorem sqstep (W : RecordWeights) {p a n : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hn : 0 < n) (hd : ¬ p ∣ n) (c : ℕ) :
    W.w ((p ^ a * n) ^ 2) c = (a + c) * W.w (n ^ 2) c := by
  rw [mul_pow, ← pow_mul, W.step hp (by positivity)
    (fun h => hd (hp.dvd_of_dvd_pow h)) (by positivity)]
  simp

theorem oddscore (W : RecordWeights) {q t : ℕ} (hq : q.Prime) (ht : 0 < t)
    (hd : ¬ q ∣ t) : f (q * t ^ 2) + 1 = W.w (t ^ 2) 1 := by
  have hq1 := hq.one_lt
  have ht1 : 0 < t ^ 2 := pow_pos ht 2
  have h := W.score (n := q ^ 1 * t ^ 2) (by rw [pow_one]; nlinarith)
  have hnd : ¬ q ∣ t ^ 2 := fun h => hd (hq.dvd_of_dvd_pow h)
  rw [W.step hq (by positivity) hnd (by decide : 0 < 1),
    W.step hq (by positivity) hnd (by decide : 0 < 1)] at h
  simpa using h

theorem switched_lt {q p u : ℕ} (hq : 0 < q) (hu : 0 < u) (hqp : q < p ^ 2) :
    (q * u) ^ 2 < q * (p * u) ^ 2 := by
  have h := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hqp hq)
    (pow_pos hu 2)
  simpa only [mul_pow, sq q, mul_assoc] using h

theorem large_exp (W : RecordWeights) {q p t : ℕ} (hq : q.Prime) (hp : p.Prime)
    (ht : 0 < t) (hd : ¬ q ∣ t) (hpt : p ∣ t) (hqp : q < p ^ 2)
    (hr : IsRecord (q * t ^ 2)) : t.factorization p = 1 := by
  have hv := (hp.dvd_iff_one_le_factorization ht.ne').mp hpt
  by_contra hn
  let v := t.factorization p - 1
  let u := ordCompl[p] t
  have hvp : 0 < v := by dsimp [v]; omega
  have hv1 : t.factorization p = v + 1 := by dsimp [v]; omega
  have hu : 0 < u := Nat.ordCompl_pos p ht.ne'
  have hpu : ¬ p ∣ u := Nat.not_dvd_ordCompl hp ht.ne'
  have ht0 : t = p ^ (v+1) * u := by
    rw [← hv1]
    exact (Nat.ordProj_mul_ordCompl_eq_self t p).symm
  let z := p ^ v * u
  have hz : 0 < z := mul_pos (pow_pos hp.pos _) hu
  have htz : t = p * z := by rw [ht0, pow_succ]; dsimp [z]; ring
  have hqz : ¬ q ∣ z := fun h => hd (htz ▸ dvd_mul_of_dvd_right h p)
  have hlt : (q*z)^2 < q*t^2 := by rw [htz]; exact switched_lt hq.pos hz hqp
  have hs := W.strict hr hlt
  have old := W.oddscore hq ht hd
  rw [ht0, W.sqstep hp (by omega) hu hpu, ← ht0] at old
  have hqz1 : 1 < (q*z)^2 := by
    have h := Nat.le_mul_of_pos_right q hz
    have h2 := hq.two_le
    nlinarith
  have new := W.score hqz1
  have splitq (c) : W.w ((q*z)^2) c = (1+c)*W.w (z^2) c := by
    simpa using W.sqstep hq (by decide : 0 < 1) hz hqz c
  rw [splitq, splitq, W.sqstep hp hvp hu hpu, W.sqstep hp hvp hu hpu] at new
  have h := Nat.mul_le_mul_left v (W.mono (u^2))
  simp only [Nat.add_zero, Nat.one_mul] at new
  nlinarith

theorem split_unit (W : RecordWeights) {p u : ℕ} (hp : p.Prime) (hu : 0 < u)
    (hv : u.factorization p = 1) (c : ℕ) :
    W.w (u^2) c = (1+c)*W.w ((ordCompl[p] u)^2) c := by
  have h := W.sqstep hp (by decide : 0 < 1) (Nat.ordCompl_pos p hu.ne')
    (Nat.not_dvd_ordCompl hp hu.ne') c
  have hu0 : p^1 * ordCompl[p] u = u := by
    conv_lhs => enter [1, 2]; rw [← hv]
    exact Nat.ordProj_mul_ordCompl_eq_self u p
  rwa [hu0] at h

theorem one_ratio (W : RecordWeights) {p u : ℕ} (hp : p.Prime) (hu : 0 < u)
    (hv : u.factorization p = 1) : 2 * W.w (u^2) 0 ≤ W.w (u^2) 1 := by
  rw [W.split_unit hp hu hv, W.split_unit hp hu hv]
  simpa using Nat.mul_le_mul_left 2 (W.mono ((ordCompl[p] u)^2))

theorem two_ratio (W : RecordWeights) {p r u : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hu : 0 < u) (hv : u.factorization p = 1)
    (hw : u.factorization r = 1) : 4 * W.w (u^2) 0 ≤ W.w (u^2) 1 := by
  have hr' : (ordCompl[p] u).factorization r = 1 := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne hpr.symm]
    exact hw
  have h := W.one_ratio hr (Nat.ordCompl_pos p hu.ne') hr'
  rw [W.split_unit hp hu hv, W.split_unit hp hu hv]
  omega

theorem half_prime {q : ℕ} (hq : q.Prime) (hq' : 2 < q) :
    ∃ p, p.Prime ∧ p < q ∧ q < 2*p := by
  obtain ⟨u, hu⟩ := hq.odd_of_ne_two (by omega)
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (q/2) (by omega)
  exact ⟨p, hp, by omega, by omega⟩

theorem two_primes {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 2 < p ∧ p < r ∧ r < q ∧ q < p^2 ∧ q < r^2 := by
  by_cases h : 17 ≤ q
  · obtain ⟨r, hr, hrq, hqr⟩ := half_prime hq (by omega)
    obtain ⟨p, hp, hpr, hrp⟩ := half_prime hr (by omega)
    have h5 : 5 ≤ p := by omega
    have hp4 : 4*p ≤ p^2 := by nlinarith
    have hpp : q < p^2 := by omega
    exact ⟨p, r, hp, hr, by omega, hpr, hrq, hpp,
      hpp.trans (Nat.pow_lt_pow_left hpr (by decide))⟩
  · interval_cases q <;> first
      | exact ⟨3,5,by decide⟩
      | exact ⟨5,7,by decide⟩

theorem pow_sq_gt {p a u : ℕ} (hp : p.Prime) (ha : 0 < a) (hu : 0 < u) :
    1 < (p^a*u)^2 := by
  have h1 : p ≤ p^a := by simpa using Nat.pow_le_pow_right hp.pos ha
  have h2 := Nat.le_mul_of_pos_right (p^a) hu
  have h3 := hp.two_le
  nlinarith

theorem low_shift (W : RecordWeights) {q t u a h : ℕ} (hq : q.Prime)
    (ht : 0 < t) (hu : 0 < u) (hd : ¬ q ∣ t) (h2 : ¬ 2 ∣ u)
    (teq : t = 2^a*u) (ha : 0 < a) (bound : a ≤ 3*h)
    (hpow : (2^h)^2 < q) (ratio : 4*W.w (u^2) 0 ≤ W.w (u^2) 1)
    (hr : IsRecord (q*t^2)) : False := by
  have hs : 2^(a+h)*u = 2^h*t := by rw [teq, pow_add]; ring
  have lt1 : (2^(a+h)*u)^2 < q*t^2 := by
    rw [hs, mul_pow]
    exact Nat.mul_lt_mul_of_pos_right hpow (pow_pos ht 2)
  have filt := W.strict hr lt1
  have old := W.oddscore hq ht hd
  rw [teq, W.sqstep Nat.prime_two ha hu h2, ← teq] at old
  have hpos : 0 < a+h := by omega
  have new := W.score (pow_sq_gt Nat.prime_two hpos hu)
  rw [W.sqstep Nat.prime_two hpos hu h2, W.sqstep Nat.prime_two hpos hu h2] at new
  have comp : (a+h)*W.w (u^2) 0 ≤ h*W.w (u^2) 1 := calc
    _ ≤ (4*h)*W.w (u^2) 0 := Nat.mul_le_mul_right _ (by omega)
    _ = h*(4*W.w (u^2) 0) := by ring
    _ ≤ _ := Nat.mul_le_mul_left h ratio
  nlinarith

theorem high_shift (W : RecordWeights) {q t u a h : ℕ} (hq : q.Prime)
    (ht : 0 < t) (hu : 0 < u) (hd : ¬ q ∣ t) (h2 : ¬ 2 ∣ u)
    (teq : t = 2^a*u) (ha : 3*h+1 ≤ a) (hh : 0 < h)
    (hpow : q < (2^(h+1))^2) (ratio : 2*W.w (u^2) 0 ≤ W.w (u^2) 1)
    (hr : IsRecord (q*t^2)) : False := by
  let d := a-(h+1)
  let z := 2^d*u
  have hd1 : 0 < d := by dsimp [d]; omega
  have hz : 0 < z := mul_pos (by positivity) hu
  have ht0 : t = 2^(h+1)*z := by
    rw [teq]
    dsimp [z]
    rw [← mul_assoc, ← pow_add]
    congr 2
    dsimp [d]
    omega
  have nd : ¬ q ∣ z := fun hz => hd (ht0 ▸ dvd_mul_of_dvd_right hz _)
  have lt1 : (q*z)^2 < q*t^2 := by rw [ht0]; exact switched_lt hq.pos hz hpow
  have filt := W.strict hr lt1
  have old := W.oddscore hq ht hd
  rw [teq, W.sqstep Nat.prime_two (by omega) hu h2, ← teq] at old
  have jgt : 1 < (q*z)^2 := by simpa using pow_sq_gt hq (by decide : 0 < 1) hz
  have new := W.score jgt
  have splitq (c) : W.w ((q*z)^2) c = (1+c)*W.w (z^2) c := by
    simpa using W.sqstep hq (by decide : 0 < 1) hz nd c
  rw [splitq, splitq, W.sqstep Nat.prime_two hd1 hu h2,
    W.sqstep Nat.prime_two hd1 hu h2] at new
  let b := a-(2*h+1)
  have hb : d ≤ 2*b := by dsimp [b,d]; omega
  have eqb : a+1+b = 2*(d+1) := by dsimp [b,d]; omega
  have comp : d*W.w (u^2) 0 ≤ b*W.w (u^2) 1 := calc
    _ ≤ (2*b)*W.w (u^2) 0 := Nat.mul_le_mul_right _ hb
    _ = b*(2*W.w (u^2) 0) := by ring
    _ ≤ _ := Nat.mul_le_mul_left b ratio
  have comp' : (a+1)*W.w (u^2) 1 + d*W.w (u^2) 0 ≤
      (2*(d+1))*W.w (u^2) 1 := calc
    _ ≤ (a+1)*W.w (u^2) 1 + b*W.w (u^2) 1 := Nat.add_le_add_left comp _
    _ = _ := by rw [← Nat.add_mul, eqb]
  nlinarith

theorem dyadic_bounds {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) :
    ∃ h : ℕ, 0 < h ∧ (2^h)^2 < q ∧ q < (2^(h+1))^2 := by
  let h := Nat.log 4 q
  have lo : 4^h ≤ q := Nat.pow_log_le_self 4 hq.ne_zero
  have hi : q < 4^(h+1) := Nat.lt_pow_succ_log_self (by decide) q
  have hpos : 0 < h := by
    by_contra! hh
    have h0 : h = 0 := by omega
    rw [h0] at hi
    omega
  have hne : 4^h ≠ q := by
    intro hh
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hd : 2 ∣ q := ⟨2*4^n, by rw [← hh, hn, pow_succ]; ring⟩
    have htwo := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd
    omega
  have powers (n : ℕ) : (2^n)^2 = 4^n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    rfl
  exact ⟨h, hpos, by rw [powers]; omega, by rwa [powers]⟩

theorem exclude_large (W : RecordWeights) {q t : ℕ} (hq : q.Prime)
    (ht : 0 < t) (hd : ¬ q ∣ t) (hs : ∀ p : ℕ, p.Prime → (p ∣ t ↔ p < q))
    (hr : IsRecord (q*t^2)) (hq7 : 7 ≤ q) : False := by
  obtain ⟨p, r, hp, hrp, p2, pr, rq, qp, qr⟩ := two_primes hq hq7
  let a := t.factorization 2
  let u := ordCompl[2] t
  have dtwo := (hs 2 Nat.prime_two).mpr (by omega)
  have ha : 0 < a := (Nat.prime_two.dvd_iff_one_le_factorization ht.ne').mp dtwo
  have hu : 0 < u := Nat.ordCompl_pos 2 ht.ne'
  have h2 : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two ht.ne'
  have teq : t = 2^a*u := (Nat.ordProj_mul_ordCompl_eq_self t 2).symm
  have exp1 {s : ℕ} (ps : s.Prime) (s2 : 2 < s) (sq : s < q) (qs : q < s^2) :
      u.factorization s = 1 := by
    dsimp only [u]
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (by omega : s ≠ 2)]
    exact W.large_exp hq ps ht hd ((hs s ps).mpr sq) qs hr
  have ratio := W.two_ratio hp hrp pr.ne hu (exp1 hp p2 (by omega) qp)
    (exp1 hrp (by omega) rq qr)
  obtain ⟨h, hh, lo, hi⟩ := dyadic_bounds hq hq7
  by_cases hb : a ≤ 3*h
  · exact W.low_shift hq ht hu hd h2 teq ha hb lo ratio hr
  · exact W.high_shift hq ht hu hd h2 teq (by omega) hh hi (by omega) hr

end RecordWeights
end A380033

open OMA.S_oeis_a380033 in
theorem OMA.solution : type_of% @OMA.S_oeis_a380033.main := by
  let W : A380033.RecordWeights :=
    ⟨A380033.weight, A380033.weight_mono, @A380033.weight_score, @A380033.weight_step,
      @A380033.record_lt⟩
  refine ⟨?_, A380033.primorial_records_of_score A380033.score (@A380033.eligible)⟩
  intro k hr h12 h720 h2880
  by_contra hn
  obtain ⟨q,t,hq,ht,hd,hk⟩ := A380033.single_square hr hn
  subst k
  have hs := A380033.prime_support hr hq ht hd
  have hlt : q < 7 := by
    by_contra! h
    exact W.exclude_large hq ht hd hs hr h
  have cases' := A380033.small_cases (@A380033.record_lt) (A380033.score_144_180 A380033.score) hq ht hlt hs hr
    (fun _ hp dv hsq => W.large_exp hq hp ht hd dv hsq hr) (by
      rintro rfl a ha he
      exact W.high_shift (h := 1) hq ht (by decide : 0 < 3) hd (by decide) he
        (by omega) (by decide) (by decide) (W.one_ratio Nat.prime_three (by decide)
          (by simp [Nat.prime_three.factorization_self])) hr)
  exact cases'.elim h12 (fun he => he.elim h720 h2880)
