import OMAStatements.S_oeis_a319800

/-!
# Removing the largest prime power from the nonunitary totient identity

Credit: @masmt555. Steve Ligh and Charles R. Wall, Functions of Non-Unitary
Divisors, Fibonacci Quarterly 25 (1987), pp. 333–338, Theorems 4 and 5, give
the product identities. They credit Scott Beslin for Theorem 5. Their original
Conjecture 4 states that the powerful part is even. The OEIS formal statement
asks whether the full integer is even. Source: https://www.fq.math.ca/Scanned/25-4/ligh.pdf

The unitary-divisor bijection uses Adam Carter's Lean proof, @adammcarter,
open-math-agents PR #619 (commit 528175872c). The odd-case extremum for 141
prime factors and the largest-prime extension equations were developed here.
-/

namespace OMA.LighWall
open OMA.S_oeis_a319800 Finset

/- The unitary-divisor bijection in the following seven lemmas was proved by
@adammcarter in open-math-agents PR #619, with variable names retained. -/
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem nphi_mul {a b : ℕ} (cop : a.Coprime b) : nphi (a*b) = nphi a * nphi b := by
  rw [nphi,nphi,nphi,Nat.factorization_mul_of_coprime cop,
    ← Finsupp.prod_add_index_of_disjoint]
  exact cop.disjoint_primeFactors

theorem nphi_one : nphi 1=1 := by simp [nphi]

theorem nphi_power {p : ℕ} (hp : p.Prime) (a : ℕ) :
    nphi (p^a) = if a=1 then p else Nat.totient (p^a) := by
  simp only [nphi,hp.factorization_pow]
  apply Finsupp.prod_single_index
  simp

theorem sum_prime_power {p e : ℕ} (hp : p.Prime) (he : 0<e) :
    ∑ d ∈ (p^e).divisors, nphi d = 1+p^e := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction e with
  | zero => omega
  | succ e ih =>
    rcases e with _ | a
    · have first : nphi p = p := by simpa using nphi_power hp 1
      simp [Finset.sum_range_succ,nphi_one,first]
    · have ih' := ih (Nat.succ_pos _)
      rw [Finset.sum_range_succ,ih',nphi_power hp,if_neg (by omega),Nat.totient_prime_pow_succ hp]
      obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      rw [hb]
      simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one,pow_succ]
      ring

/-- Ligh and Wall, Theorem 4, the ordinary divisor sum of the nonunitary totient. -/
theorem full_sum {n : ℕ} (hn : n≠0) : ∑ d ∈ n.divisors, nphi d =
    ∏ p ∈ n.primeFactors, (1+p^n.factorization p) := by
  classical
  let f : ArithmeticFunction ℕ := ⟨fun n => if n=0 then 0 else nphi n, by simp⟩
  have value {m : ℕ} (h : m≠0) : f m = nphi m := if_neg h
  have mult : f.IsMultiplicative := by
    refine ⟨(value one_ne_zero).trans nphi_one,?_⟩
    intro a b h
    rcases eq_or_ne a 0 with rfl|ha
    · simp
    rcases eq_or_ne b 0 with rfl|hb
    · simp
    rw [value (Nat.mul_ne_zero ha hb),value ha,value hb,nphi_mul h]
  have all (m : ℕ) : (f*ArithmeticFunction.zeta) m = ∑ d ∈ m.divisors, nphi d := by
    rw [ArithmeticFunction.mul_zeta_apply]
    apply Finset.sum_congr rfl
    intro d hd
    exact value (Nat.pos_of_mem_divisors hd).ne'
  rw [← all,(mult.mul ArithmeticFunction.isMultiplicative_zeta).multiplicative_factorization _ hn]
  change (∏ p ∈ n.factorization.support, (f*ArithmeticFunction.zeta) (p^n.factorization p)) = _
  rw [Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  rw [all,sum_prime_power (Nat.prime_of_mem_primeFactors hp)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)))]

/-- Ligh and Wall, Theorem 5 (Scott Beslin's product formula), in additive form. -/
theorem euler_balance {n : ℕ} (hn : n≠0) :
    nsum n + (∏ p ∈ n.primeFactors, (1+nphi (p^n.factorization p))) =
      ∏ p ∈ n.primeFactors, (1+p^n.factorization p) := by
  classical
  have unitary :
      ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n/d)), nphi d =
        ∏ p ∈ n.primeFactors, (1+nphi (p^n.factorization p)) := by
    rw [Finset.prod_one_add]
    apply Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p^n.factorization p)
      (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
      (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
      (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
      (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    intro d hd
    change (∏ p ∈ d.factorization.support,
        if d.factorization p=1 then p else Nat.totient (p^d.factorization p))=_
    rw [Nat.support_factorization]
    apply Finset.prod_congr rfl
    intro p hp
    rw [factorization_of_mem_udiv hd,if_pos hp,nphi_power (Nat.prime_of_mem_primeFactors hp)]
  rw [←unitary,←full_sum hn,nsum]
  simpa only [Nat.Coprime, ne_eq, not_not] using
    Finset.sum_filter_add_sum_filter_not n.divisors (fun d => Nat.gcd d (n/d)≠1) nphi

end OMA.LighWall

namespace OMA.LighWall
open OMA.S_oeis_a319800 Finset

theorem odd_powerful {n : ℕ} (hn : n ≠ 0) (odd : Odd n) (eq : nsum n=n) :
    ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p := by
  intro p hp
  have pos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  by_contra! small
  have exp : n.factorization p=1 := by omega
  have np : ¬2∣n := by obtain ⟨b,hb⟩ := odd; omega
  have pOdd : ¬2∣p := fun h => np (h.trans (Nat.dvd_of_mem_primeFactors hp))
  have ev : 2 ∣ 1+p := by omega
  have df : 2 ∣ ∏ q ∈ n.primeFactors, (1+q^n.factorization q) :=
    (show 2 ∣ 1+p^n.factorization p by simpa [exp] using ev).trans (Finset.dvd_prod_of_mem _ hp)
  have ds : 2 ∣ ∏ q ∈ n.primeFactors, (1+nphi (q^n.factorization q)) :=
    (show 2 ∣ 1+nphi (p^n.factorization p) by
      rw [nphi_power (Nat.prime_of_mem_primeFactors hp),exp,if_pos rfl]
      exact ev).trans (Finset.dvd_prod_of_mem _ hp)
  have balance := euler_balance hn
  rw [eq] at balance
  obtain ⟨a,ha⟩ := odd
  omega

theorem normalized {n : ℕ} (hn : n≠0) (odd : Odd n) (eq : nsum n=n) :
    (∏ p ∈ n.primeFactors, (1+((p:ℚ)^n.factorization p)⁻¹)) -
      (∏ p ∈ n.primeFactors, (1+((p:ℚ)^n.factorization p)⁻¹-(p:ℚ)⁻¹)) = 1 := by
  have powN : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = n := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self hn
  have first : (∏ p ∈ n.primeFactors, (1+((p:ℚ)^n.factorization p)⁻¹)) =
      (∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p))/(n:ℚ) := by
    rw [←powN,←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    field_simp
    ring
  have second : (∏ p ∈ n.primeFactors, (1+((p:ℚ)^n.factorization p)⁻¹-(p:ℚ)⁻¹)) =
      (∏ p ∈ n.primeFactors, (1+(nphi (p^n.factorization p):ℚ)))/(n:ℚ) := by
    rw [←powN,←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpow := odd_powerful hn odd eq p hp
    have primep := Nat.prime_of_mem_primeFactors hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast primep.ne_zero
    obtain ⟨a,ex⟩ : ∃ a, n.factorization p = a+1 := ⟨n.factorization p-1,by omega⟩
    rw [ex,nphi_power primep,if_neg (by omega),Nat.totient_prime_pow_succ primep]
    push_cast [Nat.cast_sub primep.one_le]
    rw [pow_succ]
    field_simp
    ring
  have balance := euler_balance hn
  rw [eq] at balance
  have balance' : (n:ℚ) + (∏ p ∈ n.primeFactors, (1+(nphi (p^n.factorization p):ℚ))) =
      ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p) := by exact_mod_cast balance
  rw [first,second,←sub_div]
  apply (div_eq_iff (by exact_mod_cast hn : (n:ℚ)≠0)).2
  linarith
end OMA.LighWall

namespace OMA.LighWall
open Finset

theorem product_difference_mono {ι : Type*} (s : Finset ι) (x X y Y : ι → ℚ)
    (localBounds : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ X i ∧ 0 ≤ y i ∧ y i ≤ Y i ∧ Y i ≤ 1) :
    (∏ i ∈ s, (1+x i)) - (∏ i ∈ s, (1+x i-y i)) ≤
    (∏ i ∈ s, (1+X i)) - (∏ i ∈ s, (1+X i-Y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have bi := localBounds i (mem_insert_self ..)
    have bs j (hj : j∈s) := localBounds j (mem_insert_of_mem hj)
    have old := ih bs
    let a := ∏ j ∈ s, (1+x j)
    let b := ∏ j ∈ s, (1+x j-y j)
    let A := ∏ j ∈ s, (1+X j)
    let B := ∏ j ∈ s, (1+X j-Y j)
    have bpos : 0 ≤ B := Finset.prod_nonneg fun j hj => by have := bs j hj; linarith
    have da : a ≤ A := Finset.prod_le_prod (fun j hj => by have := bs j hj; linarith)
      (fun j hj => by have := bs j hj; linarith)
    have ba : B ≤ A := Finset.prod_le_prod (fun j hj => by have := bs j hj; linarith)
      (fun j hj => by have := bs j hj; linarith)
    change a-b ≤ A-B at old
    simp only [Finset.prod_insert hi]
    change (1+x i)*a-(1+x i-y i)*b ≤ (1+X i)*A-(1+X i-Y i)*B
    calc
      _ = (1+x i-y i)*(a-b)+y i*a := by ring
      _ ≤ (1+x i-y i)*(A-B)+y i*A := add_le_add
        (mul_le_mul_of_nonneg_left old (by linarith)) (mul_le_mul_of_nonneg_left da bi.2.2.1)
      _ ≤ _ := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr bi.2.1) (sub_nonneg.mpr ba),
          mul_nonneg (sub_nonneg.mpr bi.2.2.2.1) bpos]

end OMA.LighWall

namespace OMA.LighWall
open Finset OMA.S_oeis_a319800

/-- Compare the product on an arbitrary set with that on an initial segment
by pairing the unmatched elements across the cutoff. -/
theorem initial_products {S T : Finset ℕ} (card : S.card ≤ T.card)
    (f g : ℕ → ℚ) (a b : ℚ) (ha : 1≤a) (hb : 0≤b ∧ b≤1)
    (pos : ∀ j ∈ S ∪ T, 0≤f j ∧ 0≤g j)
    (outside : ∀ j ∈ S \ T, f j ≤ a ∧ b ≤ g j)
    (inside : ∀ j ∈ T \ S, a ≤ f j ∧ g j ≤ b) :
    ∏ j ∈ S, f j ≤ ∏ j ∈ T, f j ∧ ∏ j ∈ T, g j ≤ ∏ j ∈ S, g j := by
  have size := Finset.card_sdiff_le_card_sdiff_iff.mpr card
  have split (W V : Finset ℕ) (v : ℕ → ℚ) :
      (∏ j ∈ W, v j)=(∏ j ∈ W \ V,v j)*(∏ j ∈ W ∩ V,v j) := by
    rw [← Finset.prod_union (disjoint_sdiff_inter W V),sdiff_union_inter]
  rw [split S T f,split T S f,split T S g,split S T g,inter_comm T S]
  have posf := Finset.prod_nonneg (f:=f) (s:=S∩T) (fun j hj => (pos j (mem_union_left _ (mem_inter.mp hj).1)).1)
  have posg := Finset.prod_nonneg (f:=g) (s:=S∩T) (fun j hj => (pos j (mem_union_left _ (mem_inter.mp hj).1)).2)
  constructor
  · apply mul_le_mul_of_nonneg_right _ posf
    calc
      _ ≤ ∏ _j ∈ S\T, a := Finset.prod_le_prod (fun j hj => (pos j (mem_union_left _ (mem_sdiff.mp hj).1)).1) (fun j hj => (outside j hj).1)
      _ ≤ ∏ _j ∈ T\S, a := by simpa using pow_le_pow_right₀ ha size
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by linarith) (fun j hj => (inside j hj).1)
  · apply mul_le_mul_of_nonneg_right _ posg
    calc
      _ ≤ ∏ _j ∈ T\S, b := Finset.prod_le_prod (fun j hj => (pos j (mem_union_right _ (mem_sdiff.mp hj).1)).2) (fun j hj => (inside j hj).2)
      _ ≤ ∏ _j ∈ S\T, b := by simpa using pow_le_pow_of_le_one hb.1 hb.2 size
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hb.1) (fun j hj => (outside j hj).2)

private theorem square_local {x y : ℚ} (h : 2 ≤ x) (xy : x ≤ y) :
    1+(y^2)⁻¹ ≤ 1+(x^2)⁻¹ ∧
    1+(x^2)⁻¹-x⁻¹ ≤ 1+(y^2)⁻¹-y⁻¹ := by
  have x0 : 0<x := by linarith
  have y0 := x0.trans_le xy
  constructor
  · gcongr
  · field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr xy) (show 0 ≤ x*y-x-y by
      nlinarith only [mul_nonneg (show 0≤x-2 by linarith) (show 0≤y-1 by linarith),
        show 2 ≤ y from h.trans xy])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem many_prime_factors {n : ℕ} (hn : n≠0) (odd : Odd n) (eq : nsum n=n) :
    142 ≤ n.primeFactors.card := by
  classical
  by_contra! few
  let T := (Finset.range 822).filter (fun p => 2<p ∧ p.Prime)
  let f := fun p : ℕ => 1+((p:ℚ)^2)⁻¹
  let g := fun p : ℕ => 1+((p:ℚ)^2)⁻¹-(p:ℚ)⁻¹
  have tableCard : T.card=141 := by decide +kernel
  have tableGap : (∏ p ∈ T, f p)-(∏ p ∈ T, g p)<1 := by decide +kernel
  have odds (p : ℕ) (hp : p∈n.primeFactors) : 2<p := by
    have p2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have no : ¬2∣n := by obtain ⟨k,h⟩ := odd; omega
    have d := Nat.dvd_of_mem_primeFactors hp
    by_contra! le
    exact no ((show p=2 by omega) ▸ d)
  have left := normalized hn odd eq
  have exp := odd_powerful hn odd eq
  have comp := product_difference_mono n.primeFactors
    (fun p => ((p:ℚ)^n.factorization p)⁻¹) (fun p => ((p:ℚ)^2)⁻¹)
    (fun p => (p:ℚ)⁻¹) (fun p => (p:ℚ)⁻¹) (by
      intro p hp
      have p1 : (1:ℚ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      exact ⟨by positivity,inv_anti₀ (by positivity) (pow_le_pow_right₀ p1 (exp p hp)),
        by positivity,le_rfl,inv_le_one_of_one_le₀ p1⟩)
  change _ ≤ (∏ p ∈ n.primeFactors, f p)-(∏ p ∈ n.primeFactors,g p) at comp
  rw [left] at comp
  have legs := initial_products (S:=n.primeFactors) (T:=T) (by omega) f g (f 821) (g 821)
    (by norm_num [f]) (by norm_num [g]) (by
      intro p hp
      have p2 : 2<p := by
        rcases mem_union.mp hp with h|h
        · exact odds p h
        · exact (mem_filter.mp h).2.1
      have invle : (p:ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1≤p))
      dsimp [f,g]
      have invsq : (0:ℚ)≤((p:ℚ)^2)⁻¹ := by positivity
      exact ⟨by positivity,by linarith⟩)
    (by
      intro p hp
      obtain ⟨inside,out⟩ := mem_sdiff.mp hp
      have larger : 821 ≤ p := by
        by_contra! h
        exact out (mem_filter.mpr ⟨mem_range.mpr (by omega),odds p inside,Nat.prime_of_mem_primeFactors inside⟩)
      exact square_local (by norm_num : (2:ℚ)≤821) (by exact_mod_cast larger))
    (by
      intro p hp
      obtain ⟨inside,_⟩ := mem_sdiff.mp hp
      obtain ⟨h,lt,_⟩ := mem_filter.mp inside
      have upper : p ≤ 821 := Nat.le_of_lt_succ (mem_range.mp h)
      exact square_local (by exact_mod_cast lt.le) (by exact_mod_cast upper))
  linarith [legs.1,legs.2]

end OMA.LighWall

namespace OMA.LighWall

/-- Remove the largest prime power from the integer Euler identity. The quotient
C is positive and its exponent loss is exactly the q-adic valuation of C. -/
theorem extension_algebra {q b m A B : ℕ} (hq : q.Prime) (hb : 1 ≤ b)
    (hB : 0 < B) (hBA : B < A)
    (eq : m*q^(b+1) + B*(1+q^b*(q-1)) = A*(1+q^(b+1))) :
    let H := A-B
    ∃ C : ℕ, 0 < C ∧ 0 < H ∧ H < m ∧ H=q^b*C ∧ q*(m-H)=B+C ∧ q∣H ∧
        H.factorization q = b + C.factorization q ∧
        (¬q∣B → ¬q∣C ∧ H.factorization q=b) := by
  intro H
  have Hpos : 0 < H := by dsimp [H]; omega
  have ha : A=H+B := by dsimp [H]; omega
  have qp := hq.pos
  have u : 0<q^b := pow_pos qp _
  have reb : q^b*(q*m) = H + q^b*(q*H+B) := by
    rw [pow_succ,ha] at eq
    have pred : q=q-1+1 := by omega
    generalize q^b = w at eq ⊢
    generalize q-1 = v at eq pred
    rw [pred] at eq ⊢
    nlinarith only [eq]
  have dd : q^b ∣ H := by
    have dh : q^b ∣ H+q^b*(q*H+B) := reb ▸ dvd_mul_right _ _
    exact (Nat.dvd_add_iff_left (dvd_mul_right (q^b) (q*H+B))).2 dh
  obtain ⟨C,hC⟩ := dd
  have cp : 0 < C := by
    by_contra! h
    have : C=0 := by omega
    simp [this] at hC
    omega
  have cancel : q*m=C+(q*H+B) := by
    apply Nat.eq_of_mul_eq_mul_left u
    rw [Nat.mul_add,←hC]
    exact reb
  have less : H < m := by
    by_contra! le
    have bound := Nat.mul_le_mul_left q le
    omega
  have delta : q*(m-H)=B+C := by rw [Nat.mul_sub]; omega
  have val : H.factorization q = b + C.factorization q := by
    rw [hC,Nat.factorization_mul u.ne' cp.ne',Finsupp.add_apply,hq.factorization_pow,
      Finsupp.single_eq_same]
  refine ⟨C,cp,Hpos,less,hC,delta,(dvd_pow_self q (by omega : b≠0)).trans
    ((dvd_mul_right (q^b) C).trans (hC ▸ dvd_rfl)),val,?_⟩
  intro reg
  have notC : ¬q∣C := by
    intro div
    have both : q∣B+C := delta ▸ dvd_mul_right q (m-H)
    exact reg ((Nat.dvd_add_iff_left div).2 both)
  exact ⟨notC,by simpa [Nat.factorization_eq_zero_of_not_dvd notC] using val⟩

end OMA.LighWall

namespace OMA.LighWall
open Finset OMA.S_oeis_a319800

theorem exceptional_pair {S : Finset ℕ} {f : ℕ → ℕ} {q : ℕ} (hq : q.Prime)
    (hs : ∀ p ∈ S, p.Prime ∧ p < q ∧ 2 ≤ f p)
    (divA : q ∣ ∏ p ∈ S, (1+p^(f p)))
    (divB : q ∣ ∏ p ∈ S, (1+Nat.totient (p^(f p)))) :
    ∃ p ∈ S, ∃ r ∈ S, p ≠ r ∧ q ∣ 1+p^(f p) ∧ q ∣ 1+Nat.totient (r^(f r)) := by
  obtain ⟨p,hp,pa⟩ := (hq.prime.dvd_finsetProd_iff _).1 divA
  obtain ⟨r,hr,rb⟩ := (hq.prime.dvd_finsetProd_iff _).1 divB
  refine ⟨p,hp,r,hr,?_,pa,rb⟩
  rintro rfl
  obtain ⟨hp',lt,ge⟩ := hs p hp
  obtain ⟨b,hb⟩ : ∃ b, f p=b+1 := ⟨f p-1,by omega⟩
  rw [hb,Nat.totient_prime_pow_succ hp'] at rb
  rw [hb,pow_succ] at pa
  have sum : (1+p^b*(p-1))+p^b = 1+p^b*p := by
    obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero hp'.ne_zero
    rw [h]
    simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one]
    ring
  have pow : q∣p^b := (Nat.dvd_add_iff_right rb).2 (sum ▸ pa)
  have qr := (Nat.dvd_prime hp').mp (hq.dvd_of_dvd_pow pow)
  exact lt.ne (qr.resolve_left hq.ne_one).symm

/-- Concrete arithmetic data forced by any odd counterexample. All factors
remaining after deleting q lie below q and at least 141 remain. -/
theorem extension_from_solution {n : ℕ} (hn : n≠0) (odd : Odd n) (eq : nsum n=n) :
    ∃ (S : Finset ℕ) (f : ℕ → ℕ) (q b : ℕ), 141 ≤ S.card ∧ q.Prime ∧ 1 ≤ b ∧
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p < q ∧ 2 ≤ f p) ∧
      let m := ∏ p ∈ S, p^(f p)
      let A := ∏ p ∈ S, (1+p^(f p))
      let B := ∏ p ∈ S, (1+Nat.totient (p^(f p)))
      let H := A-B
      n=m*q^(b+1) ∧ ∃ C : ℕ, 0 < C ∧ 0 < H ∧ H < m ∧ H=q^b*C ∧ q*(m-H)=B+C ∧ q∣H ∧
        H.factorization q = b + C.factorization q ∧
        ((¬q∣B ∧ H.factorization q=b) ∨
          (q∣B ∧ ∃ p ∈ S, ∃ r ∈ S, p ≠ r ∧ q ∣ 1+p^f p ∧ q ∣ 1+Nat.totient (r^f r))) := by
  classical
  have big := many_prime_factors hn odd eq
  have non : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let q := n.primeFactors.max' non
  have qin := n.primeFactors.max'_mem non
  change q∈n.primeFactors at qin
  have hq := Nat.prime_of_mem_primeFactors qin
  let S := n.primeFactors.erase q
  let f := fun p => n.factorization p
  let b := f q-1
  have powerful := odd_powerful hn odd eq
  have qe := powerful q qin
  change 2≤f q at qe
  have fq : f q=b+1 := by dsimp [b]; omega
  have card : 141≤S.card := by change 141≤(n.primeFactors.erase q).card; rw [Finset.card_erase_of_mem qin]; omega
  have ss (p : ℕ) (hp : p∈S) : p.Prime ∧ 2 < p ∧ p < q ∧ 2≤f p := by
    have mem := Finset.mem_of_mem_erase hp
    have pprime := Nat.prime_of_mem_primeFactors mem
    have two := pprime.two_le
    have no : ¬2∣n := by obtain ⟨u,h⟩ := odd; omega
    have gt : 2 < p := by
      by_contra! le
      exact no ((show p=2 by omega) ▸ Nat.dvd_of_mem_primeFactors mem)
    exact ⟨pprime,gt,n.primeFactors.lt_max'_of_mem_erase_max' non hp,powerful p mem⟩
  refine ⟨S,f,q,b,card,hq,by dsimp [b]; omega,ss,?_⟩
  let m := ∏ p ∈ S, p^f p
  let A := ∏ p ∈ S, (1+p^f p)
  let B := ∏ p ∈ S, (1+Nat.totient (p^f p))
  have split (v : ℕ → ℕ) : ∏ p ∈ n.primeFactors, v p = (∏ p ∈ S,v p)*v q := by
    rw [mul_comm]
    exact (Finset.mul_prod_erase _ _ qin).symm
  have nform : n=m*q^(b+1) := by
    rw [←fq]
    exact (Nat.prod_factorization_pow_eq_self hn).symm.trans (split (fun p => p^f p))
  have expProd : ∀ p ∈ n.primeFactors, nphi (p^f p) = Nat.totient (p^f p) := by
    intro p hp
    rw [nphi_power (Nat.prime_of_mem_primeFactors hp),if_neg (by have := powerful p hp; change 2≤f p at this; omega)]
  have unitary : (∏ p ∈ n.primeFactors, (1+nphi (p^f p))) =
      B*(1+q^b*(q-1)) := by
    rw [Finset.prod_congr rfl (fun p hp => congrArg (1+·) (expProd p hp)),split,fq,
      Nat.totient_prime_pow_succ hq]
  have ee := euler_balance hn
  change nsum n + (∏ p ∈ n.primeFactors, (1+nphi (p^f p))) =
    ∏ p ∈ n.primeFactors, (1+p^f p) at ee
  rw [eq,unitary,split,fq] at ee
  change n+B*(1+q^b*(q-1))=A*(1+q^(b+1)) at ee
  rw [nform] at ee
  have bp : 0 < B := Finset.prod_pos fun _ _ => by omega
  have ba : B < A := Finset.prod_lt_prod_of_nonempty (fun _ _ => by omega) (fun p hp => by
    obtain ⟨prp,_,_,ex⟩ := ss p hp
    exact Nat.add_lt_add_left (Nat.totient_lt _ (one_lt_pow₀ prp.one_lt (by omega))) 1)
    (Finset.card_pos.mp (by omega))
  obtain ⟨C,cp,hp,hm,dd,cc,dv,val,regular⟩ := extension_algebra hq
    (by dsimp [b]; omega) bp ba ee
  refine ⟨nform,C,cp,hp,hm,dd,cc,dv,val,?_⟩
  by_cases hreg : q∣B
  · right
    have da : q∣A := by have := dvd_add dv hreg; simpa [Nat.sub_add_cancel ba.le] using this
    exact ⟨hreg,exceptional_pair hq (fun p hs => ⟨(ss p hs).1,(ss p hs).2.2⟩) da hreg⟩
  · exact Or.inl ⟨hreg,(regular hreg).2⟩

end OMA.LighWall

namespace OMA.R_oeis_a319800_R1

/-- When the new prime does not divide the second product, the full q-part
of H must account for the new exponent minus one. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ), 141 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ 2 ≤ f p) →
    let m := ∏ p ∈ S, p^f p
    let A := ∏ p ∈ S, (1+p^f p)
    let B := ∏ p ∈ S, (1+Nat.totient (p^f p))
    let H := A-B
    0 < H → H < m → ∀ q ∈ H.primeFactors, (∀ p ∈ S, p < q) →
    let C := q*(m-H)-B
    0 < C → ¬ q ∣ B → H ≠ q^(H.factorization q)*C

/-- A prime shared by the two products requires two distinct smaller primes,
one supplying each of the congruences. The valuations again fix the exponent. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ), 141 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ 2 ≤ f p) →
    let m := ∏ p ∈ S, p^f p
    let A := ∏ p ∈ S, (1+p^f p)
    let B := ∏ p ∈ S, (1+Nat.totient (p^f p))
    let H := A-B
    0 < H → H < m → ∀ q ∈ H.primeFactors, (∀ p ∈ S, p < q) →
    let C := q*(m-H)-B
    0 < C → (∃ p ∈ S, ∃ r ∈ S, p ≠ r ∧ q ∣ 1+p^f p ∧ q ∣ 1+Nat.totient (r^f r)) →
    C.factorization q < H.factorization q → H ≠ q^(H.factorization q-C.factorization q)*C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319800.main := by
  intro h1 h2 n positive hn
  by_contra h
  have odd : Odd n := Nat.not_even_iff_odd.mp h
  obtain ⟨S,f,q,b,size,primeq,bpos,support,rest⟩ :=
    OMA.LighWall.extension_from_solution (by omega) odd hn
  let m := ∏ p ∈ S, p^f p
  let A := ∏ p ∈ S, (1+p^f p)
  let B := ∏ p ∈ S, (1+Nat.totient (p^f p))
  let H := A-B
  obtain ⟨_,C,cp,hp,less,power,delta,dv,val,cases⟩ := rest
  change 0 < H at hp
  change H < m at less
  change H=q^b*C at power
  change q*(m-H)=B+C at delta
  change q∣H at dv
  change H.factorization q=b+C.factorization q at val
  have computed : q*(m-H)-B=C := by omega
  have mem := Nat.mem_primeFactors.mpr ⟨primeq,dv,hp.ne'⟩
  have good p (hs : p∈S) := And.intro (support _ hs).1
    (And.intro (support _ hs).2.1 (support _ hs).2.2.2)
  have top p (hs : p∈S) := (support _ hs).2.2.1
  rcases cases with ⟨reg,index⟩ | ⟨_,sources⟩
  · have absent := h1 S f size good hp less q mem top (computed ▸ cp) reg
    apply absent
    rw [computed,show H.factorization q=b from index]
    exact power
  · have idx : H.factorization q - C.factorization q=b := by omega
    have ii : C.factorization q < H.factorization q := by omega
    have absent := h2 S f size good hp less q mem top (computed ▸ cp) sources (computed ▸ ii)
    apply absent
    rw [computed,idx]
    exact power

end OMA.R_oeis_a319800_R1
