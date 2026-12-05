import OMAStatements.S_oeis_a086469

/-!
# Murthy's smallest prime-signature divisors

Amarnath Murthy asked in the [OEIS A086469 entry](https://oeis.org/A086469)
whether 18 is the only n whose smallest divisors of each signature sum to 2n.
Every other solution would require two distinct repeated prime factors and
a smaller exponent on the least prime factor than on another prime.
Replacing a prime power in a divisor by the same power of a smaller prime
preserves its signature. Squarefree signatures are indexed by their cardinality,
giving an upper bound at most three halves of the integer. With just two distinct
prime factors, the least divisors of each signature yield a triangular geometric sum.
Reducing it modulo a power of the larger prime rules out every additional solution.
Every remaining input passes a deterministic test on its largest prime factor and its cofactor. The inputs passing this test have natural density zero.
The remaining family
twice a power of three is settled by four explicit signature minima.
-/


namespace Murthy
open OMA.S_oeis_a086469
open scoped BigOperators
open Finset

theorem sig_primeLayer {p r e : ℕ} (hp : p.Prime) (hr : r ≠ 0) (he : e ≠ 0)
    (hpr : ¬p ∣ r) :
    primeSignature (p^e*r) = e ::ₘ primeSignature r := by
  classical
  have hno : p ∉ r.factorization.support := by
    rw [Finsupp.mem_support_iff]
    exact fun h => h (Nat.factorization_eq_zero_of_not_dvd hpr)
  unfold primeSignature
  rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hr, hp.factorization_pow,
    Finsupp.support_add_eq_union, Finsupp.support_single _ he, Finset.singleton_union,
    ← Finset.cons_eq_insert _ _ hno]
  simp only [Finset.cons_val, Multiset.map_cons, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hpr, add_zero]
  congr 1
  apply Multiset.map_congr rfl
  intro u hu
  have hne : p ≠ u := by
    intro heq
    exact hno (heq ▸ hu)
  simp [Finsupp.single_eq_of_ne hne.symm]


theorem rep_mem {n : ℕ} {s : Multiset ℕ} (hs : s ∈ n.divisors.image primeSignature) :
    (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s ∈ n.divisors ∧ primeSignature ((fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) = s := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hs
  exact Nat.sInf_mem (Set.nonempty_of_mem (show d ∈ {m : ℕ | m ∈ n.divisors ∧ primeSignature m = primeSignature d} from ⟨hd,rfl⟩))

theorem rep_le {n d : ℕ} (hd : d ∈ n.divisors) : (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n (primeSignature d) ≤ d :=
  Nat.sInf_le ⟨hd,rfl⟩

end Murthy

namespace Murthy
open OMA.S_oeis_a086469

theorem minFac_dvd_rep {n : ℕ} (hn : 1 < n)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ n → n.factorization q ≤ n.factorization n.minFac)
    {s : Multiset ℕ} (hs : s ∈ n.divisors.image primeSignature) (hs1 : s ≠ primeSignature 1) :
    n.minFac ∣ (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s := by
  classical
  let d := (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s
  obtain ⟨hmem,hsig⟩ := rep_mem hs
  have hdn : d ∣ n := (Nat.mem_divisors.mp hmem).1
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hmem).ne'
  have hd1 : d ≠ 1 := by intro h; exact hs1 (hsig.symm.trans (congrArg primeSignature h))
  let q := d.minFac
  have hq : q.Prime := Nat.minFac_prime hd1
  have qd : q ∣ d := Nat.minFac_dvd d
  have qn : q ∣ n := qd.trans hdn
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  by_contra hpd
  change ¬ p ∣ d at hpd
  have hpq : p < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le qn) (by
    intro H; apply hpd; simpa [H] using qd)
  obtain ⟨e,r,hqr,hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd0 q hq.ne_one
  have hr : r ≠ 0 := by rintro rfl; simp_all
  have he : e ≠ 0 := by rintro rfl; simp_all
  have rd : r ∣ d := hd ▸ dvd_mul_left _ _
  have qpow : q^e ∣ n := (hd ▸ dvd_mul_right _ _ : q^e ∣ d).trans hdn
  have ep : e ≤ n.factorization p := ((hq.pow_dvd_iff_le_factorization (by omega)).mp qpow).trans
    (hmax q hq qn)
  have pr : ¬p ∣ r := fun z => hpd (z.trans rd)
  have pdvd : p^e*r ∣ n :=
    ((hp.coprime_iff_not_dvd.mpr pr).pow_left e).mul_dvd_of_dvd_of_dvd
      ((hp.pow_dvd_iff_le_factorization (by omega)).mpr ep) (rd.trans hdn)
  have eqsig : primeSignature (p^e*r) = s := by
    rw [sig_primeLayer hp hr he pr, ←sig_primeLayer hq hr he hqr, ←hd]
    exact hsig
  have bound := rep_le (Nat.mem_divisors.mpr ⟨pdvd, by omega⟩)
  rw [eqsig] at bound
  change d ≤ p^e*r at bound
  exact (not_lt_of_ge bound) (hd ▸ Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hpq he) (Nat.pos_of_ne_zero hr))

theorem minFac_no_solution {n : ℕ} (hn : 1 < n)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ n → n.factorization q ≤ n.factorization n.minFac) :
    psigma n ≠ 2*n := by
  classical
  let s := primeSignature 1
  have hm : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hmem : s ∈ n.divisors.image primeSignature := Finset.mem_image_of_mem _ hm
  have h1 : (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s = 1 := by
    have hu := rep_le hm
    have hl := Nat.pos_of_mem_divisors (rep_mem hmem).1
    change (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s ≤ 1 at hu
    omega
  intro H
  change ∑ t ∈ n.divisors.image primeSignature, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n t = 2*n at H
  have hrem : n.minFac ∣ ∑ t ∈ (n.divisors.image primeSignature).erase s, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n t := by
    apply Finset.dvd_sum
    intro t ht
    exact minFac_dvd_rep hn hmax (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1
  have hu := Finset.sum_erase_add (n.divisors.image primeSignature) ((fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n) hmem
  rw [h1,H] at hu
  have hfull : n.minFac ∣ 2*n := (Nat.minFac_dvd n).trans (dvd_mul_left _ _)
  have hsub := Nat.dvd_sub hfull hrem
  have he : 2*n - (∑ t ∈ (n.divisors.image primeSignature).erase s, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n t) = 1 := by omega
  rw [he] at hsub
  exact (Nat.minFac_prime (by omega : n ≠ 1)).not_dvd_one hsub
end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset

private theorem sig_ext {p e r : ℕ} (hp : p.Prime) (hr : r ≠ 0) (hpr : ¬ p ∣ r) :
    primeSignature (p^e*r) = (fun (v : ℕ × Multiset ℕ) => if v.1=0 then v.2 else v.1 ::ₘ v.2) (e,primeSignature r) := by
  by_cases h : e=0
  · simp [h]
  · simp [h,sig_primeLayer hp hr h hpr]

theorem psigma_mul_upper {p M : ℕ} (b : ℕ) (hm : M ≠ 0) (hp : p.Prime) (hpc : ¬p ∣ M) :
    psigma (p^b*M) ≤ (∑ j ∈ Finset.range (b+1), p^j) * psigma M := by
  classical
  let A := (Finset.range (b+1)) ×ˢ (M.divisors.image primeSignature)
  let N := p^b*M
  have npos : N ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm
  have subset : N.divisors.image primeSignature ⊆ A.image (fun (v : ℕ × Multiset ℕ) => if v.1=0 then v.2 else v.1 ::ₘ v.2) := by
    intro s hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    obtain ⟨u,r,hu,hr,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hz).1
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
    have h0 : r ≠ 0 := by rintro rfl; simp_all
    have notp : ¬p ∣ r := fun h => hpc (h.trans hr)
    apply mem_image.mpr
    refine ⟨(j,primeSignature r), Finset.mem_product.mpr ⟨mem_range.mpr (by omega), ?_⟩,
      (sig_ext hp h0 notp).symm⟩
    exact mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨hr,hm⟩)
  change ∑ s ∈ N.divisors.image primeSignature, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N s ≤ _
  calc
    _ ≤ ∑ s ∈ A.image (fun (v : ℕ × Multiset ℕ) => if v.1=0 then v.2 else v.1 ::ₘ v.2), (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N s := sum_le_sum_of_subset_of_nonneg subset (by simp)
    _ ≤ ∑ z ∈ A, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N ((fun (v : ℕ × Multiset ℕ) => if v.1=0 then v.2 else v.1 ::ₘ v.2) z) := sum_image_le_of_nonneg (by simp)
    _ ≤ ∑ z ∈ A, p^z.1 * (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) M z.2 := by
      apply sum_le_sum
      rintro ⟨j,s⟩ h
      obtain ⟨hj,hs⟩ := mem_product.mp h
      have hle : j ≤ b := by simpa using hj
      obtain ⟨hr,hsg⟩ := rep_mem hs
      have rd := (Nat.mem_divisors.mp hr).1
      have hpr : ¬ p ∣ (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) M s := fun v => hpc (v.trans rd)
      have hrpos := (Nat.pos_of_mem_divisors hr).ne'
      have hsig := sig_ext (e:=j) hp hrpos hpr
      rw [hsg] at hsig
      rw [←hsig]
      exact rep_le (Nat.mem_divisors.mpr ⟨mul_dvd_mul (pow_dvd_pow p hle) rd,npos⟩)
    _ = _ := by
      rw [show A = (range (b+1)) ×ˢ (M.divisors.image primeSignature) by rfl, sum_product]
      simp only [← Finset.mul_sum, Finset.sum_mul]
      rfl
end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset

theorem sig_squarefree {n : ℕ} (hn : Squarefree n) :
    primeSignature n = Multiset.replicate n.primeFactors.card 1 := by
  unfold primeSignature
  rw [Nat.support_factorization]
  change _ = Multiset.replicate n.primeFactors.val.card 1
  rw [←Multiset.map_const]
  apply Multiset.map_congr rfl
  intro p hp
  exact Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

theorem square_sig_mem {M j : ℕ} (hm : Squarefree M) (hj : j ≤ M.primeFactors.card) :
    Multiset.replicate j 1 ∈ M.divisors.image primeSignature := by
  obtain ⟨s,hs,hj'⟩ := Finset.exists_subset_card_eq hj
  let t := ∏ p ∈ s, p
  have hd : t ∣ M := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hs).trans
    (Nat.prod_primeFactors_dvd M)
  apply Finset.mem_image.mpr
  refine ⟨t, Nat.mem_divisors.mpr ⟨hd,hm.ne_zero⟩, ?_⟩
  have hpf : t.primeFactors = s := Nat.primeFactors_prod fun p hp =>
    Nat.prime_of_mem_primeFactors (hs hp)
  rw [sig_squarefree (hm.squarefree_of_dvd hd), hpf, hj']

theorem rep_le_of_dvd {M n : ℕ} (h : M ∣ n) (hn : n ≠ 0) {s : Multiset ℕ}
    (hs : s ∈ M.divisors.image primeSignature) : (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s ≤ (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) M s := by
  obtain ⟨hr,he⟩ := rep_mem hs
  have hd := (Nat.mem_divisors.mp hr).1.trans h
  simpa only [he] using rep_le (Nat.mem_divisors.mpr ⟨hd,hn⟩)

theorem square_add_prime {M p : ℕ} (hq : p.Prime) (hs : Squarefree (p*M)) :
    psigma (p*M) ≤ p*M + psigma M := by
  classical
  let n := p*M
  have hmn : M ∣ n := dvd_mul_left _ _
  have hm := hs.squarefree_of_dvd hmn
  let sigS := M.divisors.image primeSignature
  let t := primeSignature n
  have hcard : n.primeFactors.card ≤ M.primeFactors.card+1 := by
    dsimp [n]
    rw [Nat.primeFactors_mul hq.ne_zero hm.ne_zero, hq.primeFactors, singleton_union]
    exact card_insert_le _ _
  have sub : n.divisors.image primeSignature ⊆ insert t sigS := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    have hdn := (Nat.mem_divisors.mp hd).1
    have hkd := card_le_card (Nat.primeFactors_mono hdn hs.ne_zero)
    have he := sig_squarefree (hs.squarefree_of_dvd hdn)
    by_cases h : d.primeFactors.card ≤ M.primeFactors.card
    · exact mem_insert_of_mem (he ▸ square_sig_mem hm h)
    · have heq : d.primeFactors.card = n.primeFactors.card := by omega
      exact mem_insert.mpr (Or.inl (he.trans (heq ▸ sig_squarefree hs).symm))
  change ∑ s ∈ n.divisors.image primeSignature, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s ≤ _
  calc
    _ ≤ ∑ s ∈ insert t sigS, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s := sum_le_sum_of_subset_of_nonneg sub (by simp)
    _ ≤ (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n t + ∑ s ∈ sigS, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s := by
      by_cases h : t ∈ sigS <;> simp [h,Finset.sum_insert]
    _ ≤ p*M + psigma M := by
      apply Nat.add_le_add
      · exact rep_le (Nat.mem_divisors.mpr ⟨dvd_rfl,hs.ne_zero⟩)
      · exact sum_le_sum fun i h => rep_le_of_dvd hmn hs.ne_zero h

end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset

theorem psigma_le_divisors (n : ℕ) : psigma n ≤ ∑ d ∈ n.divisors, d := by
  classical
  change ∑ s ∈ n.divisors.image primeSignature, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s ≤ _
  exact (sum_image_le_of_nonneg (by simp)).trans (sum_le_sum fun d h => rep_le h)

theorem squarefree_odd_prime {n : ℕ} (hs : Squarefree n) (hn : 2 < n) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n := by
  by_contra! h
  have sub : n.primeFactors ⊆ ({2} : Finset ℕ) := by
    intro p hp
    apply Finset.mem_singleton.mpr
    have pp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hp2 := pp.two_le
    by_contra hne
    exact h p pp (by omega) hd
  have hc := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub
  rw [Nat.prod_primeFactors_of_squarefree hs] at hc
  have : n ∣ 2 := by simpa using hc
  have := Nat.le_of_dvd (by decide : 0<2) this
  omega

theorem squarefree_ratio (n : ℕ) (hn : Squarefree n) : 2 * psigma n ≤ 3*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 2
    · have hb := psigma_le_divisors n
      have hs : 2*(∑ d ∈ n.divisors,d) ≤ 3*n := by interval_cases n <;> decide
      omega
    obtain ⟨p,hp,hp3,M,rfl⟩ := squarefree_odd_prime hn (by omega)
    have hm := hn.squarefree_of_dvd (dvd_mul_left M p)
    have hp0 := hp.two_le
    have hM := Nat.pos_of_ne_zero hm.ne_zero
    have hlt : M < p*M := by nlinarith
    have hr := ih M hlt hm
    have hu := square_add_prime hp hn
    nlinarith

theorem squarefree_large_ratio {n p : ℕ} (hn : Squarefree n) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : p ∣ n) : 10 * psigma n ≤ 13*n := by
  obtain ⟨M,rfl⟩ := hd
  have hm := hn.squarefree_of_dvd (dvd_mul_left M p)
  have hs := squarefree_ratio M hm
  have hu := square_add_prime hp hn
  nlinarith
end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset

private theorem sig_one : primeSignature 1 = 0 := by simp [primeSignature]
private theorem sig_two : primeSignature 2 = (1 ::ₘ 0) := by
  have he := sig_primeLayer (p:=2) (e:=1) (r:=1) Nat.prime_two (by decide) (by decide) (by decide)
  simpa [sig_one] using he

private theorem stats {k c : ℕ} (hc : c=1 ∨ c=2) :
    (primeSignature (3^k*c)).card = (if k=0 then 0 else 1) + (if c=2 then 1 else 0) ∧
    (primeSignature (3^k*c)).sum = k + (if c=2 then 1 else 0) := by
  rcases hc with rfl|rfl <;> by_cases h : k=0
  all_goals first
    | subst k; simp [sig_one,sig_two]
    | rw [sig_primeLayer Nat.prime_three (by decide) h (by decide)]; simp [sig_one,sig_two,h]

private theorem rep_three {b j c : ℕ} (hj : 2≤j) (hb : j≤b) (hc : c=1 ∨ c=2) :
    (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) (3^b*2) (primeSignature (3^j*c)) = 3^j*c := by
  have hcdiv : c ∣ 2 := (Nat.dvd_prime Nat.prime_two).mpr hc
  have hd : 3^j*c ∈ (3^b*2).divisors :=
    Nat.mem_divisors.mpr ⟨mul_dvd_mul (pow_dvd_pow 3 hb) hcdiv,by positivity⟩
  obtain ⟨hr,heq⟩ := rep_mem (Finset.mem_image_of_mem primeSignature hd)
  obtain ⟨u,v,hu,hv,H⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hr).1
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hu
  rw [H] at heq ⊢
  have hv12 := (Nat.dvd_prime Nat.prime_two).mp hv
  have hcard := congrArg Multiset.card heq
  have hsum := congrArg Multiset.sum heq
  rw [(stats hv12).1,(stats hc).1] at hcard
  rw [(stats hv12).2,(stats hc).2] at hsum
  have hj0 : j ≠ 0 := by omega
  rcases hc with rfl|rfl <;> rcases hv12 with rfl|rfl <;> by_cases h : k=0 <;>
    simp_all <;> omega

theorem three_large (k : ℕ) : psigma (3^(k+3)*2) ≠ 2*(3^(k+3)*2) := by
  classical
  let N := 3^(k+3)*2
  let T := 3^(k+2)
  let D : Finset ℕ := {1,T,2*T,3*T,6*T}
  have hT : 2≤T := by dsimp [T]; exact le_trans (by decide : 2≤3^2) (Nat.pow_le_pow_right (by decide) (by omega))
  have NN : N = 6*T := by dsimp [N,T]; ring
  have h0 : N ≠ 0 := by rw [NN]; omega
  have h1 : (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N (primeSignature 1) = 1 := by
    have hd := Nat.one_mem_divisors.mpr h0
    have lo := Nat.pos_of_mem_divisors (rep_mem (Finset.mem_image_of_mem primeSignature hd)).1
    have hi := rep_le hd
    omega
  have H : ∀ d ∈ D, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N (primeSignature d) = d := by
    intro d hd
    simp only [D,mem_insert, mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl
    · exact h1
    · simpa [N,T] using rep_three (b:=k+3) (j:=k+2) (c:=1) (by omega) (by omega) (Or.inl rfl)
    · simpa [N,T,mul_comm] using rep_three (b:=k+3) (j:=k+2) (c:=2) (by omega) (by omega) (Or.inr rfl)
    · have z : 3*T = 3^(k+3) := by dsimp [T]; ring
      simpa [z,N] using rep_three (b:=k+3) (j:=k+3) (c:=1) (by omega) (by omega) (Or.inl rfl)
    · have z : 6*T = 3^(k+3)*2 := NN.symm
      simpa [z,N] using rep_three (b:=k+3) (j:=k+3) (c:=2) (by omega) (by omega) (Or.inr rfl)
  have sub : D.image primeSignature ⊆ N.divisors.image primeSignature := by
    apply image_subset_image
    intro d hd
    rw [Nat.mem_divisors]
    refine ⟨?_,h0⟩
    simp only [D,mem_insert,mem_singleton] at hd
    rw [NN]
    rcases hd with rfl|rfl|rfl|rfl|rfl
    · exact one_dvd _
    · exact dvd_mul_left _ _
    · exact ⟨3,by ring⟩
    · exact ⟨2,by ring⟩
    · exact dvd_rfl
  have Hsum : (∑ d ∈ D,d) ≤ psigma N := by
    change _ ≤ ∑ s ∈ N.divisors.image primeSignature, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N s
    calc
      _ = ∑ d ∈ D,(fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N (primeSignature d) := sum_congr rfl fun d hd => (H d hd).symm
      _ = ∑ s ∈ D.image primeSignature, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N s := by
        rw [Finset.sum_image]
        intro i hi j hj h
        exact (H i hi).symm.trans ((congrArg ((fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N) h).trans (H j hj))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by simp)
  have HD : ∑ d ∈ D,d = 1+12*T := by
    simp [D,Finset.sum_insert,show 1≠T by omega,show 1≠2*T by omega,
      show 1≠3*T by omega,show 1≠6*T by omega,show T≠2*T by omega,
      show T≠3*T by omega,show T≠6*T by omega,show 2*T≠3*T by omega,
      show 2*T≠6*T by omega,show 3*T≠6*T by omega] <;> omega
  change psigma N ≠ 2*N
  rw [HD] at Hsum
  omega
end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset

private theorem geom_nat (p b : ℕ) (hp : 1≤p) :
    (p-1)*(∑ j ∈ range (b+1),p^j) + 1 = p^(b+1) := by
  have h : p = (p-1)+1 := by omega
  induction b with
  | zero => simp; omega
  | succ b ih => rw [sum_range_succ,pow_succ p (b+1)]; nlinarith [congrArg (fun z => p^(b+1)*z) h]

private theorem power_ratio {p M b : ℕ} (hm : M≠0) (hp : p.Prime) (hpc : ¬p∣M)
    (h : psigma (p^b*M) = 2*(p^b*M)) : 2*M*(p-1) < p*psigma M := by
  let S := ∑ j ∈ range (b+1), p^j
  have hu := psigma_mul_upper b hm hp hpc
  rw [h] at hu
  change 2*(p^b*M) ≤ S*psigma M at hu
  have hg : (p-1)*S+1 = p^(b+1) := geom_nat p b hp.one_le
  have pp := hp.two_le
  have hb : 0 < p^b := pow_pos hp.pos _
  have hmpos : 0 < M := by omega
  have hf : 0 < psigma M := by
    by_contra! hf
    have z : psigma M = 0 := by omega
    rw [z,mul_zero] at hu
    exact (not_lt_of_ge hu) (by positivity)
  have lhs : p^b * (2*M*(p-1)) ≤ (p-1)*S*psigma M := by
    calc
      _ = (p-1)*(2*(p^b*M)) := by ring
      _ ≤ (p-1)*(S*psigma M) := Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  have rhs : (p-1)*S*psigma M < p^b*(p*psigma M) := by
    have z := congrArg (fun v : ℕ => v * psigma M) hg
    rw [pow_succ] at z
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left (lhs.trans_lt rhs)

private theorem even_max {b M : ℕ} (hb : 2 ≤ b) (hs : Squarefree M) (hm : ¬2∣M) :
    psigma (2^b*M) ≠ 2*(2^b*M) := by
  have hn : 1 < 2^b*M := by
    have pp := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    have hmpos := Nat.pos_of_ne_zero hs.ne_zero
    nlinarith
  apply minFac_no_solution hn
  have hd : 2 ∣ 2^b*M := ((pow_dvd_pow 2 (show 1≤b by omega)) : 2^1 ∣ 2^b) |>.trans (dvd_mul_right _ _) |> (by simp : 2^1 ∣ 2^b*M → 2 ∣ 2^b*M)
  have he := (Nat.minFac_eq_two_iff _).mpr hd
  intro q hq _
  rw [he]
  by_cases hh : q=2
  · simp [hh]
  · rw [Nat.factorization_mul (by positivity) hs.ne_zero, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne hh,Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm,add_zero,zero_add]
    exact le_trans (hs.natFactorization_le_one q) (by omega)

theorem one_repeated {p M b : ℕ} (hp : p.Prime) (hm : Squarefree M) (hpc : ¬p∣M)
    (hb : 2≤b) (h : psigma (p^b*M) = 2*(p^b*M)) : p^b*M = 18 := by
  have hratio := power_ratio hm.ne_zero hp hpc h
  have hbasic := squarefree_ratio M hm
  have hmpos := Nat.pos_of_ne_zero hm.ne_zero
  have hp2 := hp.two_le
  by_cases hg : 5 ≤ p
  · have hmul := Nat.mul_le_mul_left p hbasic
    have hp' : p = p-1+1 := by omega
    have hh := Nat.mul_le_mul_right M hg
    nlinarith
  · interval_cases p
    · exact False.elim (even_max hb hm hpc h)
    · by_cases hM : 2<M
      · obtain ⟨r,hr,hr3,hrM⟩ := squarefree_odd_prime hm hM
        have hr5 : 5≤r := by
          by_contra! hc
          interval_cases r <;> norm_num at hr <;> contradiction
        have hz := squarefree_large_ratio hm hr hr5 hrM
        norm_num at hratio
        omega
      · interval_cases M
        · norm_num at hratio hbasic
          omega
        · obtain ⟨k,hk⟩ : ∃ k, b=k+2 := ⟨b-2,by omega⟩
          subst b
          cases k with
          | zero => decide
          | succ t => exact False.elim (three_large t h)
    · norm_num at hp
end Murthy


namespace Murthy
open OMA.S_oeis_a086469 Finset
theorem sig_pp {p : ℕ} (hp : p.Prime) (i : ℕ) :
    primeSignature (p^i) = (fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) i := by
  by_cases h : i=0
  · simp [h,primeSignature]
  · simpa [h,primeSignature] using (sig_primeLayer hp (r:=1) (by decide) h hp.not_dvd_one)
theorem sig_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (i j : ℕ) :
    primeSignature (p^i*q^j) = (fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) i + (fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) j := by
  by_cases hi : i=0
  · simp [hi,sig_pp hq]
  · have hc : ¬p ∣ q^j := by
      intro H
      have h := hp.dvd_of_dvd_pow H
      exact hne ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one)
    rw [sig_primeLayer hp (pow_ne_zero _ hq.ne_zero) hi hc,sig_pp hq]
    simp [hi]
theorem pair_sig_unique {i j k l : ℕ} (h : (fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) i+(fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) j=(fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) k+(fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) l) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  have raw := congrArg Multiset.sum h
  have raw2 := congrArg (fun s : Multiset ℕ => (s.map (fun x => x*x)).sum) h
  have ts (t : ℕ) : ((fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) t).sum=t ∧ (((fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) t).map (fun x=>x*x)).sum=t*t := by
    by_cases ht : t=0 <;> simp [ht]
  have hs : i+j=k+l := by simpa only [Multiset.sum_add,ts] using raw
  have hs2 : i*i+j*j=k*k+l*l := by simpa only [Multiset.map_add,Multiset.sum_add,ts] using raw2
  have he : ((i:ℤ)-k)*((i:ℤ)-l)=0 := by
    zify at hs hs2
    nlinarith [sq_nonneg ((i:ℤ)+j-k-l),congrArg (fun t : ℤ => t*t) hs,
      congrArg (fun t : ℤ => t*(i:ℤ)) hs]
  rcases mul_eq_zero.mp he with he|he
  · left; omega
  · right; omega
private theorem swapped_ge {p q j i : ℕ} (hpq : p ≤ q) (hji : j ≤ i) :
    p^i*q^j ≤ p^j*q^i := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hji
  have hsub := Nat.pow_le_pow_left hpq t
  rw [pow_add,pow_add]
  exact (by nlinarith [Nat.mul_le_mul_left (p^j*q^j) hsub])
theorem pairRep {p q a b i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (hij : (i,j) ∈ (fun (a b : ℕ) => ((Finset.range (a+1)) ×ˢ Finset.range (b+1)).filter (fun z => z.2 ≤ z.1 ∨ a < z.2)) a b) :
    (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) (p^a*q^b) ((fun (z : ℕ × ℕ) => (fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) z.1 + (fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) z.2) (i,j)) = p^i*q^j := by
  obtain ⟨⟨hi,hj⟩,horder⟩ : (i ≤ a ∧ j ≤ b) ∧ (j ≤ i ∨ a<j) := by simpa  using hij
  let n := p^a*q^b
  have h0 : n ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
  have hd : p^i*q^j ∈ n.divisors := Nat.mem_divisors.mpr ⟨mul_dvd_mul (pow_dvd_pow p hi) (pow_dvd_pow q hj),h0⟩
  have heq : primeSignature (p^i*q^j) = (fun (z : ℕ × ℕ) => (fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) z.1 + (fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) z.2) (i,j) := sig_pair hp hq hpq.ne i j
  rw [←heq]
  apply Nat.le_antisymm (rep_le hd)
  obtain ⟨hm,hs⟩ := rep_mem (Finset.mem_image_of_mem primeSignature hd)
  obtain ⟨u,v,hu,hv,hrep⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hm).1
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
  obtain ⟨l,hl,rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
  rw [hrep] at hs ⊢
  rw [sig_pair hp hq hpq.ne,sig_pair hp hq hpq.ne] at hs
  rcases pair_sig_unique hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · apply swapped_ge hpq.le (horder.resolve_right (by omega))
end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset

theorem psigma_pair_sum {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q) (hab : a ≤ b) :
    psigma (p^a*q^b) = ∑ z ∈ (fun (a b : ℕ) => ((Finset.range (a+1)) ×ˢ Finset.range (b+1)).filter (fun z => z.2 ≤ z.1 ∨ a < z.2)) a b,(fun (p q : ℕ) (z : ℕ × ℕ) => p^z.1*q^z.2) p q z := by
  classical
  let n := p^a*q^b
  have hn : n ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
  have EQ : n.divisors.image primeSignature = ((fun (a b : ℕ) => ((Finset.range (a+1)) ×ˢ Finset.range (b+1)).filter (fun z => z.2 ≤ z.1 ∨ a < z.2)) a b).image (fun (z : ℕ × ℕ) => (fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) z.1 + (fun (e : ℕ) => if e=0 then (0 : Multiset ℕ) else e ::ₘ 0) z.2) := by
    ext s
    constructor
    · intro H
      obtain ⟨d,hd,rfl⟩ := mem_image.mp H
      obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
      obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
      obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
      rw [sig_pair hp hq hpq.ne]
      apply mem_image.mpr
      by_cases hor : j ≤ i ∨ a < j
      · exact ⟨(i,j),by simpa  using And.intro (And.intro hi hj) hor,rfl⟩
      · refine ⟨(j,i),?_,by simp [add_comm]⟩
        simp ; omega
    · intro H
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp H
      obtain ⟨⟨hi,hj⟩,horder⟩ : (i ≤ a ∧ j ≤ b) ∧ (j ≤ i ∨ a<j) := by simpa  using hij
      exact mem_image.mpr ⟨p^i*q^j,Nat.mem_divisors.mpr ⟨mul_dvd_mul (pow_dvd_pow p hi) (pow_dvd_pow q hj),hn⟩,
        sig_pair hp hq hpq.ne i j⟩
  change ∑ s ∈ n.divisors.image primeSignature, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s = _
  rw [EQ,Finset.sum_image]
  · apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    exact pairRep hp hq hpq hij
  · rintro ⟨i,j⟩ h1 ⟨k,l⟩ h2 eq
    obtain ⟨⟨hi,hj⟩,ho⟩ : (i ≤ a ∧ j ≤ b) ∧ (j ≤ i ∨ a<j) := by simpa  using h1
    obtain ⟨⟨hk,hl⟩,ho'⟩ : (k ≤ a ∧ l ≤ b) ∧ (l ≤ k ∨ a<l) := by simpa  using h2
    rcases pair_sig_unique eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · congr 1 <;> omega

theorem pair_tri_mod {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (hab : a < b) (H : psigma (p^a*q^b)=2*(p^a*q^b)) :
    q^(a+1) ∣ ∑ i ∈ range (a+1), p^i*(∑ j ∈ range (i+1), q^j) := by
  classical
  let A := (range (a+1)) ×ˢ (range (b+1))
  let low := A.filter (fun z => z.2 ≤ z.1)
  let high := A.filter (fun z => a<z.2)
  have hj (z : ℕ×ℕ) (hz : z ∈ A) : z.1 ≤ a := by
    simpa using (Finset.mem_product.mp hz).1
  have split : (fun (a b : ℕ) => ((Finset.range (a+1)) ×ˢ Finset.range (b+1)).filter (fun z => z.2 ≤ z.1 ∨ a < z.2)) a b = low ∪ high := by
    ext u; simp [low,high,A]; tauto
  have dis : Disjoint low high := by
    rw [Finset.disjoint_left]
    intro z h H
    obtain ⟨hd,hl⟩ := mem_filter.mp h
    have hu := (mem_filter.mp H).2
    have := hj z hd
    omega
  have hass := psigma_pair_sum hp hq hpq hab.le
  rw [split,Finset.sum_union dis,H] at hass
  have hl : (∑ z ∈ low, (fun (p q : ℕ) (z : ℕ × ℕ) => p^z.1*q^z.2) p q z) = ∑ i ∈ range (a+1), p^i*(∑ j ∈ range (i+1), q^j) := by
    rw [show low = A.filter (fun z => z.2 ≤ z.1) by rfl, Finset.sum_filter,show A = _ ×ˢ _ by rfl, sum_product]
    apply sum_congr rfl
    intro i hi
    have ihi : i ≤ a := by simpa using hi
    change (∑ j ∈ range (b+1), if j ≤ i then p^i*q^j else 0) = _
    rw [←Finset.sum_filter, Finset.mul_sum]
    have heq : (range (b+1)).filter (fun j => j ≤ i) = range (i+1) := by
      ext j
      simp; omega
    rw [heq]
  have hbig : q^(a+1) ∣ ∑ z ∈ high, (fun (p q : ℕ) (z : ℕ × ℕ) => p^z.1*q^z.2) p q z := by
    apply dvd_sum
    intro z hz
    have hle : a+1 ≤ z.2 := (mem_filter.mp hz).2
    exact (pow_dvd_pow q hle).trans (dvd_mul_left _ _)
  have hc : q^(a+1) ∣ 2*(p^a*q^b) := (pow_dvd_pow q hab).trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  rw [hass] at hc
  rw [hl] at hc
  exact (Nat.dvd_add_left hbig).mp hc
end Murthy

namespace Murthy
open Finset
private theorem weightedGeom (q : ℤ) (a : ℕ) :
    (2*q-1)*((q-1)*(∑ i ∈ range (a+1), (2:ℤ)^i*(∑ j ∈ range (i+1), q^j))) +
      (2*q-1)*(2^(a+1)-1)+q = q*(2*q)^(a+1) := by
  have h : (q-1)*(∑ i ∈ range (a+1), (2:ℤ)^i*(∑ j ∈ range (i+1), q^j)) =
      q*(∑ i ∈ range (a+1), (2*q)^i) - (∑ i ∈ range (a+1), (2:ℤ)^i) := by
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [←Finset.mul_sum,←Finset.mul_sum,←mul_assoc,mul_comm (q-1),mul_assoc,mul_geom_sum,pow_succ,mul_pow]
    ring
  rw [h]
  have hq := mul_geom_sum (2*q) (a+1)
  have h2 := mul_geom_sum (2:ℤ) (a+1)
  norm_num only [Int.reduceSub,one_mul] at h2
  rw [h2]
  nlinarith [congrArg (fun t : ℤ => q*t) hq]

private theorem small_congruence {q a : ℕ} (hq : 2 ≤ q)
    (hd : q^(a+1) ∣ ∑ i ∈ range (a+1), 2^i*(∑ j ∈ range (i+1), q^j)) :
    q^(a+1) ∣ (2*q-1)*(2^(a+1)-1)+q := by
  have hd' : (q:ℤ)^(a+1) ∣ ∑ i ∈ range (a+1), (2:ℤ)^i*(∑ j ∈ range (i+1), (q:ℤ)^j) := by
    exact_mod_cast hd
  have hv : (q:ℤ)^(a+1) ∣ (q:ℤ)*(2*q)^(a+1) := by
    rw [mul_pow]
    exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hu := hd'.trans ((dvd_mul_left _ ((q:ℤ)-1)).trans (dvd_mul_left _ (2*(q:ℤ)-1)))
  have H := dvd_sub hv hu
  have Z := weightedGeom (q:ℤ) a
  have E : (q:ℤ)*(2*q)^(a+1) - (2*q-1)*((q-1)*(∑ i ∈ range (a+1), (2:ℤ)^i*(∑ j ∈ range (i+1), (q:ℤ)^j))) =
      (2*q-1)*(2^(a+1)-1)+q := by linarith
  rw [E] at H
  have v1 : 1 ≤ 2*q := by omega
  have v2 : 1 ≤ (2:ℕ)^(a+1) := Nat.one_le_pow _ _ (by decide)
  rw [←Int.natCast_dvd_natCast]
  push_cast [Nat.cast_sub v1,Nat.cast_sub v2]
  exact H

private theorem powerGrowth {q A a : ℕ} (hq : 2≤q) (hbase : 5*2^A < q^A) (ha : A≤a) :
    5*2^a < q^a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    rw [show A+(k+1) = (A+k)+1 by omega,pow_succ,pow_succ]
    have h1 := Nat.mul_lt_mul_of_pos_right ih (by decide : 0<2)
    have h2 := Nat.mul_le_mul_left (q^(A+k)) hq
    nlinarith

theorem pair_two_big {q a b : ℕ} (hq : q.Prime) (h2q : 2<q) (ha : 2≤a) (hab : a<b) :
    OMA.S_oeis_a086469.psigma (2^a*q^b) ≠ 2*(2^a*q^b) := by
  intro H
  have hd := small_congruence hq.two_le (pair_tri_mod Nat.prime_two hq h2q hab H)
  have hpos : 0 < (2*q-1)*(2^(a+1)-1)+q := by omega
  have hbound := Nat.le_of_dvd hpos hd
  have hmul := Nat.mul_le_mul (Nat.sub_le (2*q) 1) (Nat.sub_le (2^(a+1)) 1)
  have hpow : 1≤(2:ℕ)^a := Nat.one_le_pow _ _ (by decide)
  have hmq := Nat.mul_le_mul_left q hpow
  have haux : q^(a+1) ≤ q*(5*2^a) := by
    rw [pow_succ 2] at hmul hbound
    nlinarith
  have bound : q^a ≤ 5*2^a := by
    rw [pow_succ,mul_comm] at haux
    exact Nat.le_of_mul_le_mul_left haux hq.pos
  by_cases q5 : 5≤q
  · have hbase : 5*2^2<q^2 := lt_of_lt_of_le (by decide : 5*2^2<5^2) (Nat.pow_le_pow_left q5 _)
    exact (not_lt_of_ge bound) (powerGrowth hq.two_le hbase ha)
  · have eq : q=3 := by interval_cases q <;> first | rfl | norm_num at hq
    subst q
    by_cases a4 : 4≤a
    · exact (not_lt_of_ge bound) (powerGrowth (by decide : 2≤3) (by decide : 5*2^4<3^4) a4)
    · interval_cases a <;> norm_num at hd
end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset

private theorem geomBound (p b : ℕ) (hp : 1 ≤ p) :
    (p-1)*(∑ j ∈ range (b+1),p^j)+1 = p^(b+1) := by
  have h : p=p-1+1 := by omega
  induction b with
  | zero => simp; omega
  | succ b ih => rw [sum_range_succ,pow_succ p (b+1)]; nlinarith [congrArg (fun z => p^(b+1)*z) h]

theorem oddPair {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p<q) :
    psigma (p^a*q^b) ≠ 2*(p^a*q^b) := by
  intro H
  have hq5 : 5 ≤ q := by
    by_contra! h
    have eq : q=4 := by omega
    subst q; norm_num at hq
  have hnot : ¬q∣p^a := by
    intro h; have z := hq.dvd_of_dvd_pow h
    exact hpq.ne' (((Nat.dvd_prime hp).mp z).resolve_left hq.ne_one)
  have hu := psigma_mul_upper b (pow_ne_zero a hp.ne_zero) hq hnot
  rw [mul_comm (q^b),H] at hu
  have hf := psigma_le_divisors (p^a)
  rw [Nat.sum_divisors_prime_pow hp] at hf
  let S := ∑ j ∈ range (a+1), p^j
  let T := ∑ j ∈ range (b+1), q^j
  change psigma (p^a) ≤ S at hf
  change 2*(p^a*q^b) ≤ T*psigma (p^a) at hu
  have hfull := hu.trans (Nat.mul_le_mul_left T hf)
  have A := geomBound p a hp.one_le
  have B := geomBound q b hq.one_le
  change (p-1)*S+1=p^(a+1) at A
  change (q-1)*T+1=q^(b+1) at B
  have hz : 2*(p-1)*(q-1) ≥ p*q := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hp3
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hq5
    rw [hi,hj,show 3+i-1=2+i by omega,show 5+j-1=4+j by omega]
    nlinarith
  have X := Nat.mul_le_mul_left ((p-1)*(q-1)) hfull
  have Y := Nat.mul_le_mul_right (p^a*q^b) hz
  have Z := congrArg₂ (· * ·) A B
  rw [pow_succ,pow_succ] at Z
  nlinarith

theorem has_three {n : ℕ} (hn : 1<n) (ha : 2 ≤ n.factorization n.minFac)
    (hmore : ∃ r : ℕ, r.Prime ∧ r∣n ∧ n.factorization n.minFac < n.factorization r)
    (H : psigma n = 2*n) : 3 ≤ n.primeFactors.card := by
  classical
  obtain ⟨q,hq,hd,hab⟩ := hmore
  let p := n.minFac
  change n.factorization p < n.factorization q at hab
  change 2 ≤ n.factorization p at ha
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpq : p<q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le hd) (by intro h; rw [←h] at hab; omega)
  have hpS : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd n,by omega⟩
  have hqS : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩
  by_contra! small
  have sub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have scard : ({p,q} : Finset ℕ).card=2 := by simp [hpq.ne]
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have Z := Nat.prod_primeFactors_pow_factorization (by omega : n≠0)
  rw [←eq] at Z
  simp only [Finset.prod_insert (by simp [hpq.ne] : p∉({q}:Finset ℕ)), Finset.prod_singleton] at Z
  rw [Z] at H
  by_cases h2 : p=2
  · have hpq2 : 2 < q := h2 ▸ hpq
    rw [h2] at H
    have HA : 2 ≤ n.factorization 2 := h2 ▸ ha
    have HAB : n.factorization 2 < n.factorization q := h2 ▸ hab
    exact pair_two_big hq hpq2 HA HAB H
  · exact oddPair hp hq (by have := hp.two_le; omega) hpq H

end Murthy

namespace Murthy
theorem single_three {n : ℕ} (hn : 1<n) (hs : n.factorization n.minFac = 1)
    (h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p*p∣n ∧ q*q∣n) :
    3 ≤ n.primeFactors.card := by
  classical
  obtain ⟨p,q,hp,hq,hpq,hdp,hdq⟩ := h
  have h0 : n ≠ 0 := by omega
  have pi := (hp.pow_dvd_iff_le_factorization h0).mp (by simpa [pow_two] using hdp : p^2 ∣ n)
  have qi := (hq.pow_dvd_iff_le_factorization h0).mp (by simpa [pow_two] using hdq : q^2 ∣ n)
  have hpmin : n.minFac ≠ p := by rintro eq; rw [←eq] at pi; omega
  have hqmin : n.minFac ≠ q := by rintro eq; rw [←eq] at qi; omega
  have SC : ({n.minFac,p,q} : Finset ℕ).card=3 := by simp [hpmin,hqmin,hpq]
  have sub : ({n.minFac,p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd n,h0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right _ _).trans hdp,h0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq,(dvd_mul_right _ _).trans hdq,h0⟩
  simpa [SC] using Finset.card_le_card sub
end Murthy
namespace Murthy
open OMA.S_oeis_a086469

end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset
open Classical


private theorem card_sig (n : ℕ) : (primeSignature n).card = n.primeFactors.card := by
  simp [primeSignature, Nat.support_factorization]

private theorem card_bound {M : ℕ} {s : Multiset ℕ} (hs : s ∈ (fun n : ℕ => n.divisors.image primeSignature) M) :
    s.card ≤ M.primeFactors.card := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
  rw [card_sig]
  exact card_le_card (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp hd).2)

private theorem sig_mul {q r : ℕ} (hq : q.Prime) (hr : r≠0) (hqr : ¬q∣r) :
    primeSignature (q*r) = 1 ::ₘ primeSignature r := by
  simpa using sig_primeLayer (e:=1) hq hr (by decide) hqr

private theorem enumerate {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) {z : ℕ} (hz : z ∈ (q*M).divisors) :
    (∃ d ∈ M.divisors, primeSignature d = primeSignature z ∧ d ≤ z) ∨
    (∃ r ∈ M.divisors, z=q*r ∧ (primeSignature r).card=M.primeFactors.card) := by
  have hqm : ¬q∣M := fun h => (lt_irrefl q) (hl _ (Nat.mem_primeFactors.mpr ⟨hq,h,hm⟩))
  obtain ⟨a,r,ha,hr,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hz).1
  have hr' := Nat.mem_divisors.mpr ⟨hr,hm⟩
  have hr0 := (Nat.pos_of_mem_divisors hr').ne'
  rcases (Nat.dvd_prime hq).mp ha with rfl|rfl
  · exact Or.inl ⟨r,hr',by simp,by simp⟩
  by_cases he : r.primeFactors = M.primeFactors
  · exact Or.inr ⟨r,hr',rfl,by rw [card_sig,he]⟩
  have hsub := Nat.primeFactors_mono hr hm
  obtain ⟨p,hp,hpr⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hsub he)
  obtain ⟨pp,pm,_⟩ := Nat.mem_primeFactors.mp hp
  have hpr' : ¬p∣r := fun h => hpr (Nat.mem_primeFactors.mpr ⟨pp,h,hr0⟩)
  have hd := (pp.coprime_iff_not_dvd.mpr hpr').mul_dvd_of_dvd_of_dvd pm hr
  exact Or.inl ⟨p*r,Nat.mem_divisors.mpr ⟨hd,hm⟩,by
    rw [sig_mul pp hr0 hpr',sig_mul hq hr0 (fun h => hqm (h.trans hr))],
    Nat.mul_le_mul_right r (hl p hp).le⟩

private theorem adjoin_sig {M q r : ℕ} (hm : M ≠ 0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) (hr : r ∈ M.divisors) :
    primeSignature (q*r) = 1 ::ₘ primeSignature r := by
  apply sig_mul hq (Nat.pos_of_mem_divisors hr).ne'
  intro h
  exact (lt_irrefl q) (hl q (Nat.mem_primeFactors.mpr ⟨hq,h.trans (Nat.mem_divisors.mp hr).1,hm⟩))

private theorem adjoin_card {M q : ℕ} (hm : M ≠ 0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) : (q*M).primeFactors.card = M.primeFactors.card+1 := by
  rw [←card_sig,adjoin_sig hm hq hl (Nat.mem_divisors.mpr ⟨dvd_rfl,hm⟩),Multiset.card_cons,card_sig]

private theorem enumerate_sig {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) :
    (fun n : ℕ => n.divisors.image primeSignature) (q*M) = (fun n : ℕ => n.divisors.image primeSignature) M ∪ ((fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) M).image (Multiset.cons 1) := by
  ext s
  constructor
  · rintro hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    rcases enumerate hm hq hl hz with ⟨d,hd,he,_⟩|⟨r,hr,rfl,he⟩
    · exact mem_union_left _ (mem_image.mpr ⟨d,hd,he⟩)
    · apply mem_union_right _ (mem_image.mpr ⟨primeSignature r,mem_filter.mpr
        ⟨mem_image_of_mem _ hr,he⟩,(adjoin_sig hm hq hl hr).symm⟩)
  · rintro hs
    rcases mem_union.mp hs with hs | hs
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
      exact mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans
        (dvd_mul_left M q),mul_ne_zero hq.ne_zero hm⟩)
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
      obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
      exact mem_image.mpr ⟨q*d,Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left q
        (Nat.mem_divisors.mp hd).1,mul_ne_zero hq.ne_zero hm⟩,adjoin_sig hm hq hl hd⟩

private theorem disjoint_layers (M : ℕ) :
    Disjoint ((fun n : ℕ => n.divisors.image primeSignature) M) (((fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) M).image (Multiset.cons 1)) := by
  apply Finset.disjoint_left.mpr
  intro s hs hnew
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hnew
  have he := (mem_filter.mp ht).2
  have hle := card_bound hs
  rw [Multiset.card_cons] at hle
  omega

private theorem rep_old {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) {s : Multiset ℕ} (hs : s ∈ (fun n : ℕ => n.divisors.image primeSignature) M) :
    (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) (q*M) s = (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) M s := by
  have hn : s ∈ (fun n : ℕ => n.divisors.image primeSignature) (q*M) := by rw [enumerate_sig hm hq hl]; exact mem_union_left _ hs
  obtain ⟨hz,he⟩ := rep_mem hn
  obtain ⟨hd,he'⟩ := rep_mem hs
  apply le_antisymm
  · have hd' := Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans (dvd_mul_left M q),mul_ne_zero hq.ne_zero hm⟩
    simpa only [he'] using rep_le hd'
  · rcases enumerate hm hq hl hz with ⟨d,hd,hsg,hle⟩|⟨r,hr,heq,hc⟩
    · have h := rep_le hd
      rw [hsg,he] at h
      exact h.trans hle
    · have h := card_bound hs
      rw [←he,heq,adjoin_sig hm hq hl hr,Multiset.card_cons,hc] at h
      omega

private theorem rep_new {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) {s : Multiset ℕ} (hs : s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) M) :
    (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) (q*M) (1 ::ₘ s) = q * (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) M s := by
  have hkeep := (mem_filter.mp hs).1
  have hc := (mem_filter.mp hs).2
  have hn : (1 ::ₘ s) ∈ (fun n : ℕ => n.divisors.image primeSignature) (q*M) := by
    rw [enumerate_sig hm hq hl]
    exact mem_union_right _ (mem_image_of_mem _ hs)
  obtain ⟨hd,he⟩ := rep_mem hkeep
  obtain ⟨hz,he'⟩ := rep_mem hn
  apply le_antisymm
  · have hd' := Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left q (Nat.mem_divisors.mp hd).1,mul_ne_zero hq.ne_zero hm⟩
    simpa only [adjoin_sig hm hq hl hd,he] using rep_le hd'
  · rcases enumerate hm hq hl hz with ⟨d,hd,hsg,_⟩|⟨r,hr,heq,_⟩
    · have h := card_bound (M:=M) (s:=primeSignature d) (mem_image_of_mem _ hd)
      rw [hsg,he',Multiset.card_cons,hc] at h
      omega
    · rw [heq,adjoin_sig hm hq hl hr,Multiset.cons_inj_right] at he'
      rw [heq]
      apply Nat.mul_le_mul_left
      simpa only [he'] using rep_le hr

private theorem full_image {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) :
    (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) (q*M) = ((fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) M).image (Multiset.cons 1) := by
  ext s
  rw [mem_filter,enumerate_sig hm hq hl,adjoin_card hm hq hl]
  constructor
  · rintro ⟨hs,hc⟩
    rcases mem_union.mp hs with h|h
    · have hb := card_bound h
      omega
    · exact h
  · intro hs
    refine ⟨mem_union_right _ hs,?_⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    rw [Multiset.card_cons,(mem_filter.mp ht).2]

theorem adjoin_largest_prime {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) :
    psigma (q*M) = psigma M + q * (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) M ∧ (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) (q*M) = q * (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) M := by
  have sum_new : ∑ t ∈ ((fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) M).image (Multiset.cons 1), (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) (q*M) t = q * (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) M := by
    rw [sum_image (fun _ _ _ _ h => (Multiset.cons_inj_right _).mp h),Finset.mul_sum]
    exact sum_congr rfl (fun s hs => rep_new hm hq hl hs)
  constructor
  · change ∑ t ∈ (fun n : ℕ => n.divisors.image primeSignature) (q*M), (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) (q*M) t = _ + _
    rw [enumerate_sig hm hq hl,sum_union (disjoint_layers _),sum_new]
    exact congrArg (· + q * (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) M) (sum_congr rfl (fun s hs => rep_old hm hq hl hs))
  · change ∑ t ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) (q*M), (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) (q*M) t = _
    rwa [full_image hm hq hl]

end Murthy

/-! Qualitative density for the exact signature sum, by largest-prime uniqueness, a large-square tail, and Mathlib’s smooth-number bound. -/


namespace Murthy
open Finset Filter OMA.S_oeis_a086469
open scoped Topology Classical

private theorem positive_sig_for_density {m : ℕ} (hm : 0 < m) : 0 < psigma m := by
  have hs : primeSignature 1 ∈ m.divisors.image primeSignature :=
    mem_image_of_mem _ (Nat.one_mem_divisors.mpr hm.ne')
  exact (Nat.pos_of_mem_divisors (rep_mem hs).1).trans_le
    (single_le_sum (f := (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) m) (fun _ _ => Nat.zero_le _) hs)


private theorem candidate_eq {q m : ℕ} (hm : 0 < m) (hp : q.Prime)
    (hl : ∀ p ∈ m.primeFactors, p < q) (he : psigma (q*m) = 2*(q*m)) :
    (fun m : ℕ => m * (psigma m / (2*m - (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) m))) m = q*m := by
  have eq := (adjoin_largest_prime hm.ne' hp hl).1.symm.trans he
  have prod : q*(2*m - (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) m) = psigma m := by
    rw [Nat.mul_sub_left_distrib]
    have : q*(2*m) = 2*(q*m) := by ring
    omega
  have pos : 0 < 2*m-(fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) m := by
    by_contra! hn
    have := positive_sig_for_density hm
    rw [Nat.le_zero.mp hn, Nat.mul_zero] at prod
    omega
  exact (congrArg (m * ·) (Nat.div_eq_of_eq_mul_left pos prod.symm)).trans (Nat.mul_comm m q)

/-- Test only the cofactor after removing a singly occurring largest prime. -/

theorem eligible_of_solution {n : ℕ} (hs : psigma n = 2*n) : (fun n : ℕ => ∀ (q m : ℕ), q.Prime → 0 < m → (∀ p ∈ m.primeFactors, p < q) → q*m = n → (fun m : ℕ => m * (psigma m / (2*m - (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) m))) m = n) n := by
  intro q m hp hm hl h
  exact (candidate_eq hm hp hl (by rwa [h])).trans h


private theorem covering (N Y : ℕ) (hy : 0 < Y) :
    (fun N : ℕ => (Finset.Icc 1 N).filter (fun n : ℕ => ∀ (q m : ℕ), q.Prime → 0 < m → (∀ p ∈ m.primeFactors, p < q) → q*m = n → (fun m : ℕ => m * (psigma m / (2*m - (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) m))) m = n)) N ⊆ ((Nat.smoothNumbersUpTo N (Y+1)) ∪ (Ioc Y N).biUnion
      (fun p => (fun N d : ℕ => (Finset.range (N+1)).filter fun n => n ≠ 0 ∧ d ∣ n) N (p^2))) ∪ (range (N/Y+1)).image (fun m : ℕ => m * (psigma m / (2*m - (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) m))) := by
  classical
  intro n hn
  obtain ⟨hi,hs⟩ := mem_filter.mp hn
  obtain ⟨hn0,hnN⟩ := mem_Icc.mp hi
  have hpos : 0<n := hn0
  by_cases smooth : n ∈ Nat.smoothNumbers (Y+1)
  · exact mem_union_left _ (mem_union_left _ (Nat.mem_smoothNumbersUpTo.mpr ⟨hnN,smooth⟩))
  have exc : ∃ p ∈ n.primeFactors, Y < p := by
    by_contra! hh
    apply smooth
    refine ⟨hpos.ne',fun p hp => ?_⟩
    have hpm := (Nat.mem_primeFactorsList hpos.ne').mp hp
    exact Nat.lt_succ_of_le (hh p (Nat.mem_primeFactors.mpr ⟨hpm.1,hpm.2,hpos.ne'⟩))
  obtain ⟨p,hp,hpY⟩ := exc
  let q := n.primeFactors.max' ⟨p,hp⟩
  have hq : q ∈ n.primeFactors := max'_mem ..
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hq
  have hYq : Y < q := hpY.trans_le (le_max' _ p hp)
  by_cases repeated : q^2 ∣ n
  · apply mem_union_left _ (mem_union_right _ _)
    exact mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨hYq,(Nat.le_of_dvd hpos div).trans hnN⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),hpos.ne',repeated⟩⟩
  let m := n/q
  have comp : q*m = n := (Nat.mul_comm ..).trans (Nat.div_mul_cancel div)
  have hm : 0 < m := by by_contra! bad; have := Nat.le_zero.mp bad; simp_all
  have hsmall : ∀ r ∈ m.primeFactors, r<q := by
    intro r hr
    have md : m ∣ n := ⟨q,by rw [Nat.mul_comm]; exact comp.symm⟩
    have le : r≤q := le_max' _ _ (Nat.primeFactors_mono md hpos.ne' hr)
    apply lt_of_le_of_ne le
    rintro rfl
    apply repeated
    obtain ⟨k,hk⟩ := (Nat.mem_primeFactors.mp hr).2.1
    exact ⟨k,by calc n = q*m := comp.symm
                     _ = q^2*k := by rw [hk]; ring⟩
  have hmle : m≤N/Y := (Nat.le_div_iff_mul_le hy).mpr (by
    calc m*Y ≤ m*q := Nat.mul_le_mul_left _ hYq.le
         _ = n := (Nat.mul_comm ..).trans comp
         _ ≤ N := hnN)
  exact mem_union_right _ (mem_image.mpr ⟨m,mem_range.mpr (by omega),
    hs q m prime hm hsmall comp⟩)

private theorem inv_square_sum {Y N : ℕ} (hy : 0<Y) (hn : Y≤N) :
    (∑ p ∈ Ioc Y N, 1/(p:ℝ)^2) ≤ 1/(Y:ℝ) - 1/(N:ℝ) := by
  induction N,hn using Nat.le_induction with
  | base => simp
  | succ N hn ih =>
    rw [sum_Ioc_succ_top hn]
    have pos : 0 < (N:ℝ) := by exact_mod_cast hy.trans_le hn
    have delta : 1/((N:ℝ)+1)^2 ≤ 1/(N:ℝ) - 1/((N:ℝ)+1) := by
      field_simp
      nlinarith
    push_cast
    linarith

private theorem count_bound (N Y : ℕ) (hy : 0<Y) (hn : Y≤N) :
    (((fun N : ℕ => (Finset.Icc 1 N).filter (fun n : ℕ => ∀ (q m : ℕ), q.Prime → 0 < m → (∀ p ∈ m.primeFactors, p < q) → q*m = n → (fun m : ℕ => m * (psigma m / (2*m - (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) m))) m = n)) N).card : ℝ) ≤ (2^((Y+1).primesBelow.card):ℕ) * (N.sqrt:ℝ) +
      2*(N:ℝ)/Y + 1 := by
  classical
  let U := (Ioc Y N).biUnion fun p => (fun N d : ℕ => (Finset.range (N+1)).filter fun n => n ≠ 0 ∧ d ∣ n) N (p^2)
  have hb : (U.card:ℝ) ≤ (N:ℝ)/Y := by
    calc
      _ ≤ ((∑ p ∈ Ioc Y N, ((fun N d : ℕ => (Finset.range (N+1)).filter fun n => n ≠ 0 ∧ d ∣ n) N (p^2)).card : ℕ):ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ p ∈ Ioc Y N, (N:ℝ)*(1/(p:ℝ)^2) := by
        push_cast
        apply sum_le_sum
        intro p _
        rw [show ((fun N d : ℕ => (Finset.range (N+1)).filter fun n => n ≠ 0 ∧ d ∣ n) N (p^2)).card = N/(p^2) from Nat.card_multiples' ..]
        have v := (Nat.cast_div_le (m:=N) (n:=p^2) (α:=ℝ))
        rw [show (((p^2 : ℕ):ℝ)) = (p:ℝ)^2 by exact_mod_cast rfl] at v
        rw [div_eq_mul_one_div] at v
        exact v
      _ ≤ _ := by
        rw [←mul_sum, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left ((inv_square_sum hy hn).trans (sub_le_self _ (by positivity))) (by positivity)
  have hc := (card_le_card (covering N Y hy)).trans (card_union_le ..)
  have hu := card_union_le (Nat.smoothNumbersUpTo N (Y+1)) U
  have hcand := (card_image_le (s:=range (N/Y+1)) (f:=(fun m : ℕ => m * (psigma m / (2*m - (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) m))))).trans_eq (card_range _)
  have hs := Nat.smoothNumbersUpTo_card_le N (Y+1)
  have hdiv := (Nat.cast_div_le (m:=N) (n:=Y) (α:=ℝ))
  have total : ((fun N : ℕ => (Finset.Icc 1 N).filter (fun n : ℕ => ∀ (q m : ℕ), q.Prime → 0 < m → (∀ p ∈ m.primeFactors, p < q) → q*m = n → (fun m : ℕ => m * (psigma m / (2*m - (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) m))) m = n)) N).card ≤ 2^((Y+1).primesBelow.card)*N.sqrt + U.card + (N/Y+1) := by
    exact hc.trans (Nat.add_le_add (hu.trans (Nat.add_le_add_right hs _)) hcand)
  have lifted := Nat.cast_le (α:=ℝ).mpr total
  push_cast at lifted ⊢
  rw [mul_div_assoc]
  linarith only [lifted,hb,hdiv]

theorem eligible_density_zero :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun n : ℕ => ∀ (q m : ℕ), q.Prime → 0 < m → (∀ p ∈ m.primeFactors, p < q) → q*m = n → (fun m : ℕ => m * (psigma m / (2*m - (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) m))) m = n)).card:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  change Tendsto (fun N : ℕ => (((fun N : ℕ => (Finset.Icc 1 N).filter (fun n : ℕ => ∀ (q m : ℕ), q.Prime → 0 < m → (∀ p ∈ m.primeFactors, p < q) → q*m = n → (fun m : ℕ => m * (psigma m / (2*m - (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) m))) m = n)) N).card:ℝ)/(N:ℝ)) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨Y,hY⟩ := exists_nat_gt (4/ε)
  have hy' : 0 < (Y:ℝ) := lt_trans (by positivity) hY
  have hy : 0 < Y := Nat.cast_pos.mp hy'
  let D := 2^((Y+1).primesBelow.card)
  filter_upwards [eventually_ge_atTop (max Y ((D*Y)^2))] with N hN
  have nY : Y ≤ N := (Nat.le_max_left ..).trans hN
  have npos : 0 < (N:ℝ) := by exact_mod_cast hy.trans_le nY
  have nlarge : (D*Y)^2 ≤ N := (Nat.le_max_right ..).trans hN
  have hsqrt : D*Y ≤ N.sqrt := Nat.le_sqrt'.mpr nlarge
  have hb : D*N.sqrt*Y ≤ N := by
    calc
      _ = (D*Y)*N.sqrt := by ring
      _ ≤ N.sqrt*N.sqrt := Nat.mul_le_mul_right N.sqrt hsqrt
      _ ≤ N := Nat.sqrt_le N
  have hreal : (D:ℝ)*N.sqrt*(Y:ℝ) ≤ N := by exact_mod_cast hb
  have hsm := (le_div_iff₀ hy').mpr hreal
  have hone : 1 ≤ (N:ℝ)/Y := (one_le_div hy').mpr (by exact_mod_cast nY)
  have hc := count_bound N Y hy nY
  change (((fun N : ℕ => (Finset.Icc 1 N).filter (fun n : ℕ => ∀ (q m : ℕ), q.Prime → 0 < m → (∀ p ∈ m.primeFactors, p < q) → q*m = n → (fun m : ℕ => m * (psigma m / (2*m - (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) m))) m = n)) N).card:ℝ) ≤ (D:ℝ)*N.sqrt + 2*(N:ℝ)/Y + 1 at hc
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ npos).mpr
  have hb' : (((fun N : ℕ => (Finset.Icc 1 N).filter (fun n : ℕ => ∀ (q m : ℕ), q.Prime → 0 < m → (∀ p ∈ m.primeFactors, p < q) → q*m = n → (fun m : ℕ => m * (psigma m / (2*m - (fun n : ℕ => ∑ s ∈ (fun n : ℕ => ((fun n : ℕ => n.divisors.image primeSignature) n).filter (fun s => s.card = n.primeFactors.card)) n, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) m))) m = n)) N).card:ℝ) ≤ 4*(N:ℝ)/Y := by
    rw [mul_div_assoc] at hc ⊢
    linarith only [hc,hsm,hone]
  apply hb'.trans_lt
  have he' := (div_lt_iff₀ he).mp hY
  apply (div_lt_iff₀ hy').mpr
  nlinarith only [mul_lt_mul_of_pos_right he' npos]

theorem density_zero :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter fun n => psigma n = 2*n).card:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero (fun N => by positivity) _ eligible_density_zero
  intro N
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr (card_le_card _)
  intro n hn
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1,eligible_of_solution hn.2⟩



end Murthy

namespace OMA.R_oeis_a086469_R1
open Finset
open scoped Classical
open OMA.S_oeis_a086469

/-- When the smallest prime occurs just once, any remaining counterexample
must have two distinct primes whose squares divide the integer. -/
def H1 : Prop := ∀ n : ℕ, (∀ (q m : ℕ), q.Prime → 0 < m → (∀ p ∈ m.primeFactors, p < q) → q*m = n →
      let full := (m.divisors.image primeSignature).filter (fun s => s.card = m.primeFactors.card)
      let G := ∑ s ∈ full, sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}
      m * (psigma m / (2*m-G)) = n) → 1 < n → n.factorization n.minFac = 1 →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p*p ∣ n ∧ q*q ∣ n) →
    psigma n ≠ 2*n

/-- When the smallest prime is repeated, any remaining counterexample
must have a prime factor of strictly greater multiplicity and at least three
distinct prime factors overall. -/
def H2 : Prop := ∀ n : ℕ, (∀ (q m : ℕ), q.Prime → 0 < m → (∀ p ∈ m.primeFactors, p < q) → q*m = n →
      let full := (m.divisors.image primeSignature).filter (fun s => s.card = m.primeFactors.card)
      let G := ∑ s ∈ full, sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}
      m * (psigma m / (2*m-G)) = n) → 1 < n → 3 ≤ n.primeFactors.card → 2 ≤ n.factorization n.minFac →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization n.minFac < n.factorization r) →
    psigma n ≠ 2*n

theorem classify_at (n : ℕ) (hn : 1 ≤ n)
    (remSingle : 1 < n → n.factorization n.minFac = 1 →
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p*p ∣ n ∧ q*q ∣ n) → psigma n ≠ 2*n)
    (remRepeated : 1 < n → 3 ≤ n.primeFactors.card → 2 ≤ n.factorization n.minFac →
      (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization n.minFac < n.factorization r) → psigma n ≠ 2*n)
    (h : psigma n = 2*n) : n=18 := by
  have non1 : n ≠ 1 := by
    rintro rfl
    have hb := Murthy.psigma_le_divisors 1
    rw [h] at hb
    contradiction
  have hn1 : 1<n := by omega
  have hmore : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization n.minFac < n.factorization r := by
    by_contra! bad
    exact Murthy.minFac_no_solution hn1 bad h
  by_cases two : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p*p ∣ n ∧ q*q ∣ n
  · have pos := (Nat.minFac_prime non1).factorization_pos_of_dvd (by omega : n≠0) (Nat.minFac_dvd n)
    by_cases first : n.factorization n.minFac = 1
    · exact False.elim (remSingle hn1 first two h)
    · exact False.elim (remRepeated hn1 (Murthy.has_three hn1 (by omega) hmore h) (by omega) hmore h)
  have hns : ¬ Squarefree n := by
    intro hs
    obtain ⟨r,hr,hd,lt⟩ := hmore
    have hp := Nat.minFac_prime non1
    have := Nat.factorization_eq_one_of_squarefree hs hp (Nat.minFac_dvd n)
    have := hs.natFactorization_le_one r
    omega
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  obtain ⟨p,hp0,hp2⟩ := hns
  have hp : p.Prime := hp0
  obtain ⟨b,M,hpc,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n≠0) p hp.ne_one
  have hM0 : M ≠ 0 := by rintro rfl; simp_all
  have hb : 2≤b := by
    have hq : p^2 ∣ n := by simpa [pow_two] using hp2
    have hf := (hp.pow_dvd_iff_le_factorization (by omega : n≠0)).mp hq
    rwa [he,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hM0,hp.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hpc, add_zero] at hf
  have hsM : Squarefree M := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro r hr hsq
    have hrp : p ≠ r := by
      rintro rfl
      exact hpc ((dvd_mul_right _ _).trans hsq)
    exact two ⟨p,r,hp,hr,hrp,hp2,hsq.trans (he ▸ dvd_mul_left _ _)⟩
  rw [he] at h ⊢
  exact Murthy.one_repeated hp hsM hpc hb h
/-- Unconditional classification for every number with at most two prime divisors. -/
theorem two_prime_support {n : ℕ} (hn : 1 ≤ n) (hs : n.primeFactors.card ≤ 2)
    (h : psigma n = 2*n) : n=18 := by
  apply classify_at n hn _ _ h
  · intro hn1 first both _
    have := Murthy.single_three hn1 first both
    omega
  · intro _ triple _ _ _
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086469.main := by
  intro remSingle remRepeated n hn h
  have hRemaining := Murthy.eligible_of_solution h
  exact classify_at n hn (remSingle n hRemaining) (remRepeated n hRemaining) h
end OMA.R_oeis_a086469_R1
