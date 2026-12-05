import OMAReductions.R_arxiv_1906_05798_R1

/-!
An odd strong alpha number has at least five distinct prime factors.
For at most four factors the divisor-sum ratio is less than three.
The only candidate ratios below three require either perfection, an
even denominator in lowest terms, or the ratio four thirds. Prime
support and rational intervals exclude perfection. Oddness excludes
the even denominator, and a multiple of three above three already
has three distinct divisors with sum exceeding four thirds of itself.
-/

namespace OMA.R_arxiv_1906_05798_R1_H2_R2

open OMA.S_arxiv_1906_05798 ArithmeticFunction Finset
open scoped BigOperators

private def ratio (p e : ℕ) : ℚ :=
  (∑ j ∈ Finset.range (e+1), (p:ℚ)^j) / (p:ℚ)^e

private def envelope (p : ℕ) : ℚ := (p:ℚ) / ((p:ℚ)-1)

private theorem ratio_pos {p e : ℕ} (hp : 0 < p) : 0 < ratio p e := by
  unfold ratio
  exact div_pos (Finset.sum_pos (by intros; positivity) ⟨0, by simp⟩) (by positivity)

private theorem ratio_upper {p e : ℕ} (hp : 1 < p) : ratio p e < envelope p := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  have hs := geom_sum_mul (p:ℚ) (e+1)
  unfold ratio envelope
  apply (div_lt_div_iff₀ (by positivity) (by linarith : (0:ℚ) < (p:ℚ)-1)).mpr
  rw [hs, pow_succ]
  linarith

private theorem envelope_mono {p q : ℕ} (hp : 1 < p) (h : p ≤ q) :
    envelope q ≤ envelope p := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  have h' : (p:ℚ) ≤ q := by exact_mod_cast h
  unfold envelope
  apply (div_le_div_iff₀ (by linarith) (by linarith : (0:ℚ) < (p:ℚ)-1)).mpr
  nlinarith

private theorem ratio_at_most {p q e : ℕ} (hp : 1 < p) (h : p ≤ q) :
    ratio q e < envelope p :=
  (ratio_upper (lt_of_lt_of_le hp h)).trans_le (envelope_mono hp h)

private theorem ratio_step {p e : ℕ} (hp : 0 < p) :
    ratio p (e+1) = ratio p e + 1 / (p:ℚ)^(e+1) := by
  have p0 : (p:ℚ) ≠ 0 := by positivity
  unfold ratio
  rw [Finset.sum_range_succ']
  simp_rw [pow_succ']
  rw [← Finset.mul_sum]
  field_simp [p0]

private theorem ratio_mono {p f e : ℕ} (hp : 0 < p) (hle : f ≤ e) :
    ratio p f ≤ ratio p e := by
  induction e, hle using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [ratio_step hp]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

private theorem support_card (n : ℕ) : cardDistinctFactors n = n.primeFactors.card := by
  simp [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]

private theorem ratio_factorization {n : ℕ} (hn : n ≠ 0) :
    (sigma 1 n : ℚ) / n = ∏ p ∈ n.primeFactors, ratio p (n.factorization p) := by
  have hs := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k := 1) hn
  simp only [mul_one] at hs
  have hn' : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hn
  calc
    _ = ((∏ p ∈ n.primeFactors, ∑ j ∈ range (n.factorization p+1), p^j : ℕ) : ℚ) /
          ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) := by
      rw [← hs, hn']
    _ = _ := by simp [ratio, Nat.cast_prod, Nat.cast_sum, Finset.prod_div_distrib]

private theorem ratio_factorization_list {n : ℕ} (hn : n ≠ 0) :
    (sigma 1 n : ℚ) / n =
      ((n.primeFactors.sort (· ≤ ·)).map (fun p => ratio p (n.factorization p))).prod := by
  rw [ratio_factorization hn]
  rw [← List.prod_toFinset _ (n.primeFactors.sort_nodup (· ≤ ·)), Finset.sort_toFinset]

private theorem prime_odd_floor {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) :
    3 ≤ p ∧ p % 2 = 1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have := pp.two_le
  have op := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  exact ⟨by have := Nat.odd_iff.mp op; omega, Nat.odd_iff.mp op⟩

private theorem triple_bound {a b c A B C i j k : ℕ}
    (hA : 1 < A) (hB : 1 < B) (hC : 1 < C)
    (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c) :
    ratio a i * ratio b j * ratio c k < envelope A * envelope B * envelope C := by
  have a0 : 0 < ratio a i := ratio_pos (by omega)
  have b0 : 0 < ratio b j := ratio_pos (by omega)
  have c0 : 0 < ratio c k := ratio_pos (by omega)
  have aB := ratio_at_most (e := i) hA ha
  have bB := ratio_at_most (e := j) hB hb
  have cB := ratio_at_most (e := k) hC hc
  have ab := mul_lt_mul aB bB.le b0 (a0.trans aB).le
  exact mul_lt_mul ab cB.le c0 (mul_pos (a0.trans aB) (b0.trans bB)).le

private def lowerBand (p : ℕ) (e : Fin 5) : ℚ := ratio p (e.val+1)

private def upperBand (p : ℕ) (e : Fin 5) : ℚ :=
  if e.val = 4 then envelope p else lowerBand p e

private def exponentBand (e : ℕ) : Fin 5 := ⟨min (e-1) 4, by omega⟩

private theorem band_contains {p e : ℕ} (hp : 1 < p) (he : 0 < e) :
    lowerBand p (exponentBand e) ≤ ratio p e ∧ ratio p e ≤ upperBand p (exponentBand e) := by
  have blow : (exponentBand e).val+1 ≤ e := by
    change min (e-1) 4 + 1 ≤ e
    omega
  refine ⟨ratio_mono (by omega) blow, ?_⟩
  unfold upperBand
  split
  · exact (ratio_upper hp).le
  · have eq : (exponentBand e).val+1 = e := by
      rename_i h
      change min (e-1) 4 ≠ 4 at h
      change min (e-1) 4 + 1 = e
      omega
    exact (congrArg (ratio p) eq).ge

private def thirdPrime (r : Fin 3) : ℕ := ![7,11,13] r

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem threeBands (r : Fin 3) (i j k : Fin 5) :
    lowerBand 3 i * lowerBand 5 j * lowerBand (thirdPrime r) k > 2 ∨
    upperBand 3 i * upperBand 5 j * upperBand (thirdPrime r) k < 2 := by
  revert r i j k
  decide +kernel

private theorem three_not_perfect {a b c i j k : ℕ}
    (pA : a.Prime) (pC : c.Prime)
    (a3 : 3 ≤ a) (b5 : 5 ≤ b) (c7 : 7 ≤ c)
    (ab : a+2 ≤ b) (bc : b+2 ≤ c) (ob : b % 2 = 1) (oc : c % 2 = 1)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    ratio a i * ratio b j * ratio c k ≠ 2 := by
  intro eq
  have ha : a = 3 := by
    by_contra! ne
    have enough : 5 ≤ a := by
      by_contra! lt
      have : a = 4 := by omega
      subst a
      exact (by decide : ¬ Nat.Prime 4) pA
    have h := triple_bound (i := i) (j := j) (k := k)
      (show 1 < 5 by decide) (show 1 < 7 by decide) (show 1 < 9 by decide)
      enough (by omega : 7 ≤ b) (by omega : 9 ≤ c)
    rw [eq] at h
    norm_num [envelope] at h
  have hb : b = 5 := by
    by_contra! ne
    have enough : 7 ≤ b := by omega
    have c11 : 11 ≤ c := by
      by_contra! lt
      have : c = 9 := by omega
      subst c
      exact (by decide : ¬ Nat.Prime 9) pC
    have h := triple_bound (i := i) (j := j) (k := k)
      (show 1 < 3 by decide) (show 1 < 7 by decide) (show 1 < 11 by decide) a3 enough c11
    rw [eq] at h
    norm_num [envelope] at h
  have hc : c ≤ 15 := by
    by_contra! lt
    have h := triple_bound (i := i) (j := j) (k := k)
      (show 1 < 3 by decide) (show 1 < 5 by decide) (show 1 < 16 by decide) a3 b5 lt
    rw [eq] at h
    norm_num [envelope] at h
  have hcp : ∃ r : Fin 3, c = thirdPrime r := by
    have h : c = 7 ∨ c = 9 ∨ c = 11 ∨ c = 13 ∨ c = 15 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ((by decide : ¬ Nat.Prime 9) pC).elim
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ((by decide : ¬ Nat.Prime 15) pC).elim
  obtain ⟨r,rfl⟩ := hcp
  subst a b
  obtain ⟨ai,bi⟩ := band_contains (p := 3) (by decide) hi
  obtain ⟨aj,bj⟩ := band_contains (p := 5) (by decide) hj
  obtain ⟨ak,bk⟩ := band_contains (p := thirdPrime r) (by omega) hk
  have lpos (p e : ℕ) (hp : 0 < p) : 0 ≤ lowerBand p (exponentBand e) := (ratio_pos hp).le
  have a0 : 0 ≤ ratio 3 i := (ratio_pos (by decide)).le
  have b0 : 0 ≤ ratio 5 j := (ratio_pos (by decide)).le
  have c0 : 0 ≤ ratio (thirdPrime r) k := (ratio_pos (by omega)).le
  rcases threeBands r (exponentBand i) (exponentBand j) (exponentBand k) with ht | ht
  · have h := mul_le_mul (mul_le_mul ai aj (lpos 5 j (by decide)) a0) ak
      (lpos (thirdPrime r) k (by omega)) (mul_nonneg a0 b0)
    exact (not_lt_of_ge (h.trans_eq eq)) ht
  · have h := mul_le_mul (mul_le_mul bi bj b0 (a0.trans bi)) bk c0
      (mul_nonneg (a0.trans bi) (b0.trans bj))
    exact (not_lt_of_ge (eq.symm.trans_le h)) ht

private theorem list_small_properties (e : ℕ → ℕ) (L : List ℕ)
    (hq : ∀ p ∈ L, p.Prime ∧ 3 ≤ p ∧ p % 2 = 1 ∧ 0 < e p)
    (hs : L.Pairwise (· < ·)) (hl : L.length ≤ 3) :
    let abundancy := (L.map (fun p => ratio p (e p))).prod
    abundancy < 3 ∧ abundancy ≠ 2 := by
  match L with
  | [] => norm_num
  | [a] =>
    obtain ⟨_,a3,_,_⟩ := hq a (by simp)
    have h := ratio_at_most (e := e a) (show 1 < 3 by decide) a3
    norm_num [envelope] at h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    constructor <;> linarith
  | [a,b] =>
    obtain ⟨_,a3,oa,_⟩ := hq a (by simp)
    obtain ⟨_,_,ob,_⟩ := hq b (by simp)
    have ab : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
    have ha := ratio_at_most (e := e a) (show 1 < 3 by decide) a3
    have hb := ratio_at_most (e := e b) (show 1 < 5 by decide) (show 5 ≤ b by omega)
    have ht := mul_lt_mul ha hb.le (ratio_pos (by omega)) (by norm_num [envelope])
    norm_num [envelope] at ht
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    constructor <;> linarith
  | [a,b,c] =>
    obtain ⟨pa,a3,oa,ea⟩ := hq a (by simp)
    obtain ⟨_,_,ob,eb⟩ := hq b (by simp)
    obtain ⟨pc,_,oc,ec⟩ := hq c (by simp)
    have ab : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
    have bc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp)
    have ht := triple_bound (a := a) (b := b) (c := c)
      (i := e a) (j := e b) (k := e c) (A := 3) (B := 5) (C := 7)
      (by decide) (by decide) (by decide) a3 (by omega) (by omega)
    norm_num [envelope] at ht
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    exact ⟨ht.trans (by norm_num),
      three_not_perfect pa pc a3 (by omega) (by omega) (by omega) (by omega) ob oc ea eb ec⟩
  | a::b::c::d::L => simp only [List.length_cons] at hl; omega

private theorem sigma_gt_input {n : ℕ} (hn : 1 < n) : n < sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  have hs : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have h := Finset.sum_le_sum_of_subset (f := id) hs
  rw [Finset.sum_pair (by omega : 1 ≠ n)] at h
  exact Nat.lt_of_succ_le (by simpa [Nat.add_comm] using h)

private theorem smallProperties {n : ℕ} (ho : Odd n) (hc : cardDistinctFactors n ≤ 3) :
    (sigma 1 n : ℚ) / n < 3 ∧ (sigma 1 n : ℚ) / n ≠ 2 := by
  let L := n.primeFactors.sort (· ≤ ·)
  have hn := ho.pos.ne'
  have hl : L.length ≤ 3 := by simpa [L, ← support_card] using hc
  have hl' : L.Pairwise (· < ·) := by
    have ho' : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hd : L.Pairwise (· ≠ ·) := Finset.sort_nodup _ _
    exact (ho'.and hd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  rw [ratio_factorization_list hn]
  refine list_small_properties n.factorization L ?_ hl' hl
  intro p hp
  have hp' : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
  have pp := Nat.prime_of_mem_primeFactors hp'
  exact ⟨pp, (prime_odd_floor ho hp').1, (prime_odd_floor ho hp').2,
    pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp')⟩


private theorem ratio_ge_one {p e : ℕ} (hp : 0 < p) : 1 ≤ ratio p e := by
  simpa [ratio] using ratio_mono (f := 0) hp (Nat.zero_le e)

private theorem ratio_antitone {p q e : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    ratio q e ≤ ratio p e := by
  induction e with
  | zero => simp [ratio]
  | succ k ih =>
    have hq : 0 < q := lt_of_lt_of_le hp hpq
    rw [ratio_step hp, ratio_step hq]
    apply add_le_add ih
    have h : (p:ℚ) ≤ q := by exact_mod_cast hpq
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h _)

private structure BoxBand where
  pLo : ℕ
  pHi : ℕ
  eLo : ℕ
  eHi : ℕ

private structure Box where
  band0 : BoxBand
  band1 : BoxBand
  band2 : BoxBand
  band3 : BoxBand

private def Box.get (B : Box) (i : Fin 4) : BoxBand :=
  match i.val with
  | 0 => B.band0
  | 1 => B.band1
  | 2 => B.band2
  | _ => B.band3

private instance : CoeFun Box (fun _ => Fin 4 → BoxBand) := ⟨Box.get⟩

private def Box.put (B : Box) (i : Fin 4) (x : BoxBand) : Box :=
  match i.val with
  | 0 => { B with band0 := x }
  | 1 => { B with band1 := x }
  | 2 => { B with band2 := x }
  | _ => { B with band3 := x }

private theorem Box.put_self (B : Box) (i : Fin 4) (x : BoxBand) : B.put i x i = x := by
  fin_cases i <;> rfl

private theorem Box.put_other (B : Box) (i j : Fin 4) (x : BoxBand) (h : j ≠ i) :
    B.put i x j = B j := by
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private def InBand (p e : ℕ) (b : BoxBand) : Prop :=
  b.pLo ≤ p ∧ (b.pHi = 0 ∨ p ≤ b.pHi) ∧ b.eLo ≤ e ∧ (b.eHi = 0 ∨ e ≤ b.eHi)

private def InBox (p e : Fin 4 → ℕ) (B : Box) : Prop := ∀ i, InBand (p i) (e i) (B i)

private def Ascending (p : Fin 4 → ℕ) : Prop :=
  ∀ i j : Fin 4, (i:ℕ) + 1 = j → p i + 2 ≤ p j

private def raise (B : Box) (i j : Fin 4) : Box :=
  B.put j { B j with pLo := max (B j).pLo ((B i).pLo+2) }

private def intersectUpper (a b : ℕ) : ℕ := if a = 0 then b else min a b

private def lower (B : Box) (i j : Fin 4) : Box :=
  if (B j).pHi = 0 then B else
    B.put i { B i with pHi := intersectUpper (B i).pHi ((B j).pHi-2) }

private def normalize (B : Box) : Box :=
  let B := raise (raise (raise B 0 1) 1 2) 2 3
  lower (lower (lower B 2 3) 1 2) 0 1

private theorem in_raise {p e : Fin 4 → ℕ} {B : Box} (h : InBox p e B)
    {i j : Fin 4} (hij : p i+2 ≤ p j) : InBox p e (raise B i j) := by
  intro k
  by_cases hk : k = j
  · subst k
    simpa [raise, Box.put_self, InBand, max_le_iff] using
      And.intro ⟨(h j).1, (Nat.add_le_add_right (h i).1 2).trans hij⟩ (h j).2
  · simpa [raise, Box.put_other _ _ _ _ hk] using h k

private theorem in_lower {p e : Fin 4 → ℕ} {B : Box} (h : InBox p e B)
    {i j : Fin 4} (hij : p i+2 ≤ p j) : InBox p e (lower B i j) := by
  by_cases hj : (B j).pHi = 0
  · simpa [lower, hj] using h
  intro k
  by_cases hk : k = i
  · subst k
    rcases h i with ⟨hp,hu,el,eu⟩
    have next := (h j).2.1.resolve_left hj
    have leSub : p i ≤ (B j).pHi-2 := by omega
    simp only [lower, if_neg hj, Box.put_self, InBand]
    refine ⟨hp, Or.inr ?_, el, eu⟩
    rcases hu with hzero | hfinite
    · simpa [intersectUpper, hzero] using leSub
    · by_cases hi : (B i).pHi = 0
      · simpa [intersectUpper, hi] using leSub
      · simpa [intersectUpper, hi] using le_min hfinite leSub
  · simpa [lower, hj, Box.put_other _ _ _ _ hk] using h k

private theorem in_normalize {p e : Fin 4 → ℕ} {B : Box}
    (h : InBox p e B) (hs : Ascending p) : InBox p e (normalize B) := by
  have h01 := hs 0 1 (by decide)
  have h12 := hs 1 2 (by decide)
  have h23 := hs 2 3 (by decide)
  exact in_lower (in_lower (in_lower (in_raise (in_raise (in_raise h h01) h12) h23)
    h23) h12) h01

private def pDown (B : Box) (i : Fin 4) (v : ℕ) : Box :=
  B.put i { B i with pHi := v }

private def pUp (B : Box) (i : Fin 4) (v : ℕ) : Box :=
  B.put i { B i with pLo := v+2 }

private def eDown (B : Box) (i : Fin 4) (v : ℕ) : Box :=
  B.put i { B i with eHi := v }

private def eUp (B : Box) (i : Fin 4) (v : ℕ) : Box :=
  B.put i { B i with eLo := v+1 }

private theorem in_pDown {p e : Fin 4 → ℕ} {B : Box} (h : InBox p e B)
    {i : Fin 4} {v : ℕ} (hv : p i ≤ v) : InBox p e (pDown B i v) := by
  intro j
  by_cases hj : j = i
  · subst j
    simp only [pDown, Box.put_self, InBand]
    exact ⟨(h i).1, Or.inr hv, (h i).2.2⟩
  · simpa [pDown, Box.put_other _ _ _ _ hj] using h j

private theorem in_pUp {p e : Fin 4 → ℕ} {B : Box} (h : InBox p e B)
    {i : Fin 4} {v : ℕ} (hv : v+2 ≤ p i) : InBox p e (pUp B i v) := by
  intro j
  by_cases hj : j = i
  · subst j
    simp only [pUp, Box.put_self, InBand]
    exact ⟨hv, (h i).2⟩
  · simpa [pUp, Box.put_other _ _ _ _ hj] using h j

private theorem in_eDown {p e : Fin 4 → ℕ} {B : Box} (h : InBox p e B)
    {i : Fin 4} {v : ℕ} (hv : e i ≤ v) : InBox p e (eDown B i v) := by
  intro j
  by_cases hj : j = i
  · subst j
    simp only [eDown, Box.put_self, InBand]
    exact ⟨(h i).1, (h i).2.1, (h i).2.2.1, Or.inr hv⟩
  · simpa [eDown, Box.put_other _ _ _ _ hj] using h j

private theorem in_eUp {p e : Fin 4 → ℕ} {B : Box} (h : InBox p e B)
    {i : Fin 4} {v : ℕ} (hv : v+1 ≤ e i) : InBox p e (eUp B i v) := by
  intro j
  by_cases hj : j = i
  · subst j
    simp only [eUp, Box.put_self, InBand]
    exact ⟨(h i).1, (h i).2.1, hv, (h i).2.2.2⟩
  · simpa [eUp, Box.put_other _ _ _ _ hj] using h j

private def boxLow (b : BoxBand) : ℚ := if b.pHi = 0 then 1 else ratio b.pHi b.eLo

private def boxHigh (b : BoxBand) : ℚ :=
  if b.eHi = 0 then envelope b.pLo else ratio b.pLo b.eHi

private theorem boxLow_nonneg (b : BoxBand) : 0 ≤ boxLow b := by
  unfold boxLow
  split
  · norm_num
  · exact (ratio_pos (by omega)).le

private theorem boxLow_le {b : BoxBand} {p e : ℕ} (h : InBand p e b) (hp : 0 < p) :
    boxLow b ≤ ratio p e := by
  unfold boxLow
  split
  · exact ratio_ge_one hp
  · rename_i hh
    have hpHi := h.2.1.resolve_left hh
    exact (ratio_antitone hp hpHi).trans (ratio_mono hp h.2.2.1)

private theorem ratio_le_boxHigh {b : BoxBand} {p e : ℕ} (h : InBand p e b)
    (hp : 1 < b.pLo) : ratio p e ≤ boxHigh b := by
  unfold boxHigh
  split
  · exact (ratio_at_most hp h.1).le
  · rename_i hh
    have heHi := h.2.2.2.resolve_left hh
    have hp0 : 0 < p := lt_of_lt_of_le (by omega) h.1
    exact (ratio_mono hp0 heHi).trans (ratio_antitone (by omega) h.1)

private inductive Search where
  | range
  | composite
  | primeCut (i : Fin 4) (v : ℕ) (lo hi : Search)
  | expCut (i : Fin 4) (v : ℕ) (lo hi : Search)

private def intervalRejected (B : Box) : Prop :=
  (∏ i, boxLow (B i)) > 2 ∨
  (∀ i, 1 < (B i).pLo) ∧
    ((∏ i, boxHigh (B i)) < 2 ∨ ((∏ i, boxHigh (B i)) ≤ 2 ∧ ∃ i, (B i).eHi = 0))

private def intervalRejected_decidable (B : Box) : Decidable (intervalRejected B) := by
  unfold intervalRejected
  infer_instance

private def certify (B : Box) : Search → Bool
  | .range => @decide _ (intervalRejected_decidable B)
  | .composite => decide (∃ i, (B i).pLo = (B i).pHi ∧ 0 < (B i).pHi ∧ ¬ (B i).pLo.Prime)
  | .primeCut i v lo hi => decide (v%2 = 1) &&
      certify (normalize (pDown B i v)) lo && certify (normalize (pUp B i v)) hi
  | .expCut i v lo hi => certify (normalize (eDown B i v)) lo && certify (normalize (eUp B i v)) hi

private theorem certify_sound {p e : Fin 4 → ℕ} (hp : ∀ i, (p i).Prime ∧ p i % 2 = 1)
    (hs : Ascending p) {B : Box} (inside : InBox p e B) {tree : Search}
    (h : certify B tree = true) : (∏ i, ratio (p i) (e i)) ≠ 2 := by
  induction tree generalizing B with
  | range =>
    have info : intervalRejected B := @of_decide_eq_true _ (intervalRejected_decidable B) h
    intro eq
    rcases info with hlow | ⟨bound,hup | ⟨hup, i, i0⟩⟩
    · have hh := Finset.prod_le_prod (s := Finset.univ)
        (fun i _ => boxLow_nonneg (B i)) (fun i _ => boxLow_le (inside i) (hp i).1.pos)
      exact not_lt_of_ge (hh.trans_eq eq) hlow
    · have hh := Finset.prod_le_prod (s := Finset.univ)
        (fun i _ => (ratio_pos (hp i).1.pos).le) (fun i _ => ratio_le_boxHigh (inside i) (bound i))
      exact not_lt_of_ge (eq.symm.trans_le hh) hup
    · have strict : ratio (p i) (e i) < boxHigh (B i) := by
        simp [boxHigh, i0]
        exact ratio_at_most (bound i) (inside i).1
      have hh := Finset.prod_lt_prod (s := Finset.univ)
        (fun i _ => ratio_pos (hp i).1.pos) (fun i _ => ratio_le_boxHigh (inside i) (bound i))
        ⟨i,Finset.mem_univ i,strict⟩
      exact (ne_of_lt (hh.trans_le hup)) eq
  | composite =>
    obtain ⟨i, eq, pos, bad⟩ : ∃ i, (B i).pLo = (B i).pHi ∧ 0 < (B i).pHi ∧ ¬ (B i).pLo.Prime :=
      of_decide_eq_true h
    have upper := (inside i).2.1.resolve_left (by omega)
    have lower := (inside i).1
    have same : p i = (B i).pLo := by omega
    exact (bad (same ▸ (hp i).1)).elim
  | primeCut i v lo hi ihlo ihhi =>
    simp only [certify, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨odd, goodLo⟩, goodHi⟩
    by_cases le : p i ≤ v
    · exact ihlo (in_normalize (in_pDown inside le) hs) goodLo
    · have gt : v+2 ≤ p i := by have := (hp i).2; omega
      exact ihhi (in_normalize (in_pUp inside gt) hs) goodHi
  | expCut i v lo hi ihlo ihhi =>
    simp only [certify, Bool.and_eq_true] at h
    by_cases le : e i ≤ v
    · exact ihlo (in_normalize (in_eDown inside le) hs) h.1
    · exact ihhi (in_normalize (in_eUp inside (by omega : v+1 ≤ e i)) hs) h.2

private def startingBox : Box := ⟨⟨3,0,1,0⟩,⟨5,0,1,0⟩,⟨7,0,1,0⟩,⟨9,0,1,0⟩⟩

private theorem startingBox_contains {p e : Fin 4 → ℕ} (ha : 3 ≤ p 0)
    (he : ∀ i, 0 < e i) (hs : Ascending p) : InBox p e startingBox := by
  intro i
  have h01 := hs 0 1 (by decide)
  have h12 := hs 1 2 (by decide)
  have h23 := hs 2 3 (by decide)
  fin_cases i
  · exact ⟨ha,Or.inl rfl,he 0,Or.inl rfl⟩
  · exact ⟨show 5 ≤ p 1 by omega,Or.inl rfl,he 1,Or.inl rfl⟩
  · exact ⟨show 7 ≤ p 2 by omega,Or.inl rfl,he 2,Or.inl rfl⟩
  · exact ⟨show 9 ≤ p 3 by omega,Or.inl rfl,he 3,Or.inl rfl⟩

private def intervalTree8 : Search :=
  .primeCut 2 11
  (.primeCut 1 5
    (.primeCut 2 9
      (.primeCut 2 7
        (.primeCut 3 19
          (.primeCut 3 13
            (.expCut 1 1
              (.expCut 2 1
                (.primeCut 3 11
                  (.primeCut 3 9
                    (.range)
                    (.expCut 3 1
                      (.range)
                      (.range)))
                  (.range))
                (.range))
              (.range))
            (.expCut 1 1
              (.range)
              (.expCut 2 1
                (.primeCut 3 17
                  (.range)
                  (.expCut 1 2
                    (.range)
                    (.range)))
                (.range))))
          (.primeCut 3 43
            (.expCut 1 1
              (.range)
              (.expCut 2 1
                (.range)
                (.primeCut 3 31
                  (.primeCut 3 25
                    (.range)
                    (.expCut 1 2
                      (.primeCut 3 29
                        (.primeCut 3 27
                          (.composite)
                          (.range))
                        (.range))
                      (.primeCut 3 29
                        (.range)
                        (.expCut 2 2
                          (.expCut 1 3
                            (.expCut 3 1
                              (.range)
                              (.range))
                            (.range))
                          (.range)))))
                  (.expCut 1 2
                    (.range)
                    (.primeCut 3 37
                      (.primeCut 3 35
                        (.primeCut 3 33
                          (.composite)
                          (.composite))
                        (.range))
                      (.range))))))
            (.range)))
        (.composite))
      (.range))
    (.range))
  (.range)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree8_valid : certify ⟨⟨3,3,1,1⟩, ⟨5,7,1,0⟩, ⟨7,15,1,0⟩, ⟨9,0,1,0⟩⟩ intervalTree8 = true := by
  decide +kernel

private def intervalTree9 : Search :=
  .primeCut 3 19
  (.primeCut 2 11
    (.primeCut 1 5
      (.primeCut 3 13
        (.range)
        (.primeCut 2 9
          (.range)
          (.expCut 1 1
            (.expCut 0 2
              (.primeCut 3 17
                (.range)
                (.expCut 2 1
                  (.range)
                  (.range)))
              (.range))
            (.range))))
      (.primeCut 2 9
        (.composite)
        (.expCut 0 2
          (.primeCut 3 15
            (.expCut 1 1
              (.range)
              (.primeCut 3 13
                (.expCut 2 1
                  (.range)
                  (.expCut 3 1
                    (.range)
                    (.expCut 1 2
                      (.expCut 2 2
                        (.expCut 3 2
                          (.range)
                          (.range))
                        (.range))
                      (.range))))
                (.range)))
            (.range))
          (.primeCut 3 15
            (.expCut 1 1
              (.primeCut 3 13
                (.expCut 0 3
                  (.expCut 2 1
                    (.expCut 3 1
                      (.range)
                      (.range))
                    (.range))
                  (.range))
                (.composite))
              (.range))
            (.expCut 1 1
              (.expCut 0 3
                (.range)
                (.expCut 2 1
                  (.range)
                  (.primeCut 3 17
                    (.expCut 0 4
                      (.range)
                      (.expCut 3 1
                        (.range)
                        (.expCut 0 5
                          (.expCut 2 2
                            (.range)
                            (.range))
                          (.range))))
                    (.range))))
              (.expCut 0 3
                (.expCut 2 1
                  (.primeCut 3 17
                    (.expCut 3 1
                      (.range)
                      (.expCut 1 2
                        (.range)
                        (.range)))
                    (.range))
                  (.primeCut 3 17
                    (.range)
                    (.expCut 1 2
                      (.expCut 3 1
                        (.range)
                        (.expCut 2 2
                          (.range)
                          (.range)))
                      (.expCut 3 1
                        (.expCut 2 2
                          (.range)
                          (.range))
                        (.range)))))
                (.expCut 2 1
                  (.primeCut 3 17
                    (.range)
                    (.expCut 0 4
                      (.expCut 1 2
                        (.expCut 3 1
                          (.range)
                          (.range))
                        (.range))
                      (.range)))
                  (.range))))))))
    (.primeCut 2 13
      (.primeCut 1 5
        (.expCut 1 1
          (.expCut 0 2
            (.primeCut 3 17
              (.primeCut 3 15
                (.composite)
                (.range))
              (.range))
            (.range))
          (.range))
        (.expCut 0 2
          (.range)
          (.expCut 1 1
            (.range)
            (.primeCut 3 17
              (.primeCut 3 15
                (.composite)
                (.expCut 0 3
                  (.range)
                  (.expCut 2 1
                    (.expCut 0 4
                      (.range)
                      (.expCut 3 1
                        (.range)
                        (.expCut 1 2
                          (.range)
                          (.expCut 0 5
                            (.range)
                            (.range)))))
                    (.expCut 0 4
                      (.expCut 3 1
                        (.range)
                        (.expCut 1 2
                          (.expCut 2 2
                            (.range)
                            (.expCut 3 2
                              (.range)
                              (.range)))
                          (.range)))
                      (.expCut 3 1
                        (.expCut 1 2
                          (.expCut 0 5
                            (.range)
                            (.expCut 0 6
                              (.expCut 2 2
                                (.range)
                                (.range))
                              (.range)))
                          (.range))
                        (.range))))))
              (.expCut 0 3
                (.range)
                (.expCut 2 1
                  (.range)
                  (.expCut 0 4
                    (.range)
                    (.expCut 1 2
                      (.range)
                      (.expCut 3 1
                        (.range)
                        (.expCut 0 5
                          (.range)
                          (.expCut 0 6
                            (.expCut 2 2
                              (.range)
                              (.expCut 1 3
                                (.range)
                                (.expCut 3 2
                                  (.range)
                                  (.range))))
                            (.expCut 2 2
                              (.expCut 1 3
                                (.range)
                                (.expCut 0 7
                                  (.range)
                                  (.expCut 3 2
                                    (.range)
                                    (.range))))
                              (.expCut 1 3
                                (.expCut 0 7
                                  (.expCut 3 2
                                    (.range)
                                    (.expCut 2 3
                                      (.range)
                                      (.expCut 3 3
                                        (.expCut 2 4
                                          (.range)
                                          (.range))
                                        (.range))))
                                  (.expCut 3 2
                                    (.expCut 0 8
                                      (.range)
                                      (.expCut 2 3
                                        (.range)
                                        (.expCut 0 9
                                          (.range)
                                          (.range))))
                                    (.range)))
                                (.range))))))))))))))
      (.composite)))
  (.primeCut 2 11
    (.primeCut 1 5
      (.primeCut 2 9
        (.primeCut 2 7
          (.primeCut 3 43
            (.range)
            (.expCut 1 1
              (.expCut 0 2
                (.primeCut 3 91
                  (.range)
                  (.expCut 2 1
                    (.primeCut 3 187
                      (.primeCut 3 139
                        (.primeCut 3 115
                          (.primeCut 3 103
                            (.range)
                            (.range))
                          (.range))
                        (.range))
                      (.range))
                    (.range)))
                (.range))
              (.range)))
          (.composite))
        (.primeCut 3 43
          (.expCut 1 1
            (.expCut 0 2
              (.primeCut 3 31
                (.primeCut 3 25
                  (.expCut 2 1
                    (.range)
                    (.primeCut 3 23
                      (.primeCut 3 21
                        (.composite)
                        (.range))
                      (.range)))
                  (.range))
                (.range))
              (.primeCut 3 31
                (.range)
                (.expCut 0 3
                  (.expCut 2 1
                    (.range)
                    (.primeCut 3 37
                      (.range)
                      (.primeCut 3 41
                        (.range)
                        (.expCut 2 2
                          (.expCut 3 1
                            (.range)
                            (.range))
                          (.range)))))
                  (.range))))
            (.expCut 0 2
              (.primeCut 3 31
                (.range)
                (.expCut 2 1
                  (.expCut 1 2
                    (.primeCut 3 37
                      (.range)
                      (.primeCut 3 41
                        (.range)
                        (.expCut 3 1
                          (.range)
                          (.range))))
                    (.range))
                  (.range)))
              (.range)))
          (.expCut 1 1
            (.expCut 0 2
              (.range)
              (.expCut 0 3
                (.range)
                (.primeCut 3 91
                  (.primeCut 3 67
                    (.expCut 2 1
                      (.primeCut 3 55
                        (.expCut 0 4
                          (.range)
                          (.primeCut 3 49
                            (.range)
                            (.primeCut 3 53
                              (.primeCut 3 51
                                (.composite)
                                (.expCut 0 5
                                  (.range)
                                  (.expCut 0 6
                                    (.expCut 3 1
                                      (.range)
                                      (.range))
                                    (.range))))
                              (.range))))
                        (.range))
                      (.primeCut 3 55
                        (.range)
                        (.expCut 0 4
                          (.primeCut 3 61
                            (.range)
                            (.primeCut 3 65
                              (.range)
                              (.expCut 2 2
                                (.expCut 3 1
                                  (.range)
                                  (.range))
                                (.range))))
                          (.range))))
                    (.expCut 2 1
                      (.range)
                      (.expCut 0 4
                        (.primeCut 3 79
                          (.primeCut 3 73
                            (.primeCut 3 71
                              (.expCut 2 2
                                (.range)
                                (.primeCut 3 69
                                  (.range)
                                  (.expCut 3 1
                                    (.range)
                                    (.expCut 2 3
                                      (.range)
                                      (.range)))))
                              (.range))
                            (.range))
                          (.range))
                        (.primeCut 3 79
                          (.range)
                          (.expCut 0 5
                            (.primeCut 3 85
                              (.expCut 2 2
                                (.primeCut 3 83
                                  (.primeCut 3 81
                                    (.range)
                                    (.range))
                                  (.range))
                                (.range))
                              (.expCut 2 2
                                (.range)
                                (.primeCut 3 89
                                  (.primeCut 3 87
                                    (.composite)
                                    (.range))
                                  (.range))))
                            (.primeCut 3 85
                              (.range)
                              (.expCut 2 2
                                (.primeCut 3 89
                                  (.expCut 0 6
                                    (.primeCut 3 87
                                      (.range)
                                      (.expCut 3 1
                                        (.range)
                                        (.range)))
                                    (.range))
                                  (.composite))
                                (.range))))))))
                  (.primeCut 3 187
                    (.expCut 2 1
                      (.range)
                      (.primeCut 3 139
                        (.expCut 0 4
                          (.range)
                          (.primeCut 3 115
                            (.primeCut 3 103
                              (.expCut 0 5
                                (.range)
                                (.primeCut 3 97
                                  (.expCut 2 2
                                    (.expCut 0 6
                                      (.range)
                                      (.primeCut 3 95
                                        (.primeCut 3 93
                                          (.composite)
                                          (.range))
                                        (.range)))
                                    (.expCut 0 6
                                      (.primeCut 3 95
                                        (.primeCut 3 93
                                          (.range)
                                          (.composite))
                                        (.range))
                                      (.primeCut 3 95
                                        (.range)
                                        (.expCut 0 7
                                          (.expCut 3 1
                                            (.expCut 2 3
                                              (.range)
                                              (.range))
                                            (.range))
                                          (.range)))))
                                  (.expCut 2 2
                                    (.range)
                                    (.expCut 0 6
                                      (.range)
                                      (.primeCut 3 101
                                        (.primeCut 3 99
                                          (.composite)
                                          (.range))
                                        (.range))))))
                              (.range))
                            (.range)))
                        (.range)))
                    (.range)))))
            (.expCut 0 2
              (.primeCut 3 91
                (.primeCut 3 67
                  (.expCut 2 1
                    (.expCut 1 2
                      (.range)
                      (.primeCut 3 55
                        (.range)
                        (.primeCut 3 61
                          (.expCut 1 3
                            (.primeCut 3 59
                              (.primeCut 3 57
                                (.range)
                                (.expCut 3 1
                                  (.range)
                                  (.range)))
                              (.range))
                            (.range))
                          (.expCut 1 3
                            (.range)
                            (.primeCut 3 65
                              (.primeCut 3 63
                                (.range)
                                (.composite))
                              (.range))))))
                    (.expCut 1 2
                      (.primeCut 3 55
                        (.range)
                        (.primeCut 3 61
                          (.range)
                          (.primeCut 3 65
                            (.primeCut 3 63
                              (.composite)
                              (.composite))
                            (.expCut 2 2
                              (.range)
                              (.expCut 3 1
                                (.range)
                                (.expCut 2 3
                                  (.range)
                                  (.range)))))))
                      (.range)))
                  (.expCut 2 1
                    (.range)
                    (.expCut 1 2
                      (.range)
                      (.range))))
                (.primeCut 3 187
                  (.expCut 2 1
                    (.range)
                    (.expCut 1 2
                      (.range)
                      (.primeCut 3 139
                        (.primeCut 3 115
                          (.primeCut 3 103
                            (.range)
                            (.expCut 1 3
                              (.expCut 2 2
                                (.primeCut 3 109
                                  (.primeCut 3 107
                                    (.primeCut 3 105
                                      (.range)
                                      (.expCut 3 1
                                        (.range)
                                        (.range)))
                                    (.range))
                                  (.range))
                                (.range))
                              (.range)))
                          (.expCut 1 3
                            (.primeCut 3 127
                              (.expCut 2 2
                                (.range)
                                (.primeCut 3 121
                                  (.primeCut 3 119
                                    (.primeCut 3 117
                                      (.composite)
                                      (.range))
                                    (.range))
                                  (.range)))
                              (.range))
                            (.primeCut 3 127
                              (.expCut 2 2
                                (.primeCut 3 121
                                  (.range)
                                  (.expCut 1 4
                                    (.primeCut 3 125
                                      (.primeCut 3 123
                                        (.range)
                                        (.range))
                                      (.range))
                                    (.range)))
                                (.range))
                              (.expCut 2 2
                                (.primeCut 3 133
                                  (.expCut 1 4
                                    (.range)
                                    (.primeCut 3 131
                                      (.primeCut 3 129
                                        (.composite)
                                        (.range))
                                      (.range)))
                                  (.range))
                                (.primeCut 3 133
                                  (.range)
                                  (.expCut 1 4
                                    (.primeCut 3 137
                                      (.primeCut 3 135
                                        (.range)
                                        (.expCut 2 3
                                          (.range)
                                          (.expCut 3 1
                                            (.range)
                                            (.range))))
                                      (.range))
                                    (.range)))))))
                        (.primeCut 3 163
                          (.expCut 1 3
                            (.range)
                            (.primeCut 3 151
                              (.expCut 2 2
                                (.range)
                                (.primeCut 3 145
                                  (.expCut 1 4
                                    (.range)
                                    (.primeCut 3 143
                                      (.primeCut 3 141
                                        (.composite)
                                        (.composite))
                                      (.range)))
                                  (.range)))
                              (.range)))
                          (.range)))))
                  (.range)))
              (.range)))))
      (.expCut 0 2
        (.range)
        (.primeCut 2 9
          (.composite)
          (.primeCut 3 43
            (.primeCut 3 31
              (.expCut 1 1
                (.range)
                (.primeCut 3 25
                  (.expCut 0 3
                    (.range)
                    (.primeCut 3 23
                      (.primeCut 3 21
                        (.composite)
                        (.expCut 2 1
                          (.range)
                          (.expCut 0 4
                            (.expCut 1 2
                              (.range)
                              (.expCut 3 1
                                (.expCut 2 2
                                  (.range)
                                  (.expCut 1 3
                                    (.range)
                                    (.range)))
                                (.range)))
                            (.expCut 1 2
                              (.expCut 3 1
                                (.expCut 0 5
                                  (.expCut 2 2
                                    (.range)
                                    (.expCut 2 3
                                      (.range)
                                      (.range)))
                                  (.range))
                                (.range))
                              (.range)))))
                      (.composite)))
                  (.range)))
              (.range))
            (.range)))))
    (.primeCut 1 5
      (.primeCut 2 13
        (.primeCut 3 43
          (.expCut 1 1
            (.expCut 0 2
              (.range)
              (.primeCut 3 31
                (.primeCut 3 25
                  (.expCut 0 3
                    (.primeCut 3 23
                      (.expCut 2 1
                        (.primeCut 3 21
                          (.range)
                          (.expCut 3 1
                            (.range)
                            (.range)))
                        (.range))
                      (.composite))
                    (.range))
                  (.expCut 0 3
                    (.range)
                    (.expCut 2 1
                      (.primeCut 3 29
                        (.expCut 0 4
                          (.primeCut 3 27
                            (.range)
                            (.range))
                          (.range))
                        (.expCut 0 4
                          (.range)
                          (.expCut 0 5
                            (.expCut 3 1
                              (.range)
                              (.range))
                            (.range))))
                      (.range))))
                (.expCut 0 3
                  (.range)
                  (.expCut 2 1
                    (.range)
                    (.primeCut 3 37
                      (.expCut 0 4
                        (.primeCut 3 35
                          (.primeCut 3 33
                            (.composite)
                            (.range))
                          (.range))
                        (.primeCut 3 35
                          (.range)
                          (.expCut 0 5
                            (.expCut 3 1
                              (.range)
                              (.range))
                            (.range))))
                      (.expCut 0 4
                        (.range)
                        (.primeCut 3 41
                          (.primeCut 3 39
                            (.composite)
                            (.range))
                          (.range))))))))
            (.expCut 0 2
              (.primeCut 3 31
                (.primeCut 3 25
                  (.range)
                  (.expCut 1 2
                    (.expCut 2 1
                      (.primeCut 3 29
                        (.primeCut 3 27
                          (.range)
                          (.range))
                        (.range))
                      (.range))
                    (.range)))
                (.expCut 1 2
                  (.primeCut 3 37
                    (.expCut 2 1
                      (.range)
                      (.primeCut 3 35
                        (.primeCut 3 33
                          (.composite)
                          (.range))
                        (.range)))
                    (.range))
                  (.primeCut 3 37
                    (.expCut 2 1
                      (.primeCut 3 35
                        (.primeCut 3 33
                          (.range)
                          (.composite))
                        (.range))
                      (.range))
                    (.expCut 2 1
                      (.range)
                      (.primeCut 3 41
                        (.expCut 1 3
                          (.primeCut 3 39
                            (.range)
                            (.expCut 3 1
                              (.expCut 2 2
                                (.range)
                                (.range))
                              (.range)))
                          (.range))
                        (.expCut 1 3
                          (.range)
                          (.expCut 3 1
                            (.expCut 2 2
                              (.expCut 1 4
                                (.range)
                                (.range))
                              (.range))
                            (.range))))))))
              (.range)))
          (.expCut 1 1
            (.range)
            (.expCut 0 2
              (.primeCut 3 91
                (.primeCut 3 67
                  (.expCut 1 2
                    (.range)
                    (.primeCut 3 55
                      (.expCut 2 1
                        (.range)
                        (.primeCut 3 49
                          (.primeCut 3 47
                            (.primeCut 3 45
                              (.composite)
                              (.range))
                            (.range))
                          (.range)))
                      (.range)))
                  (.range))
                (.range))
              (.primeCut 3 91
                (.range)
                (.expCut 0 3
                  (.primeCut 3 187
                    (.expCut 1 2
                      (.expCut 2 1
                        (.range)
                        (.primeCut 3 139
                          (.range)
                          (.primeCut 3 163
                            (.range)
                            (.primeCut 3 175
                              (.range)
                              (.expCut 2 2
                                (.primeCut 3 181
                                  (.range)
                                  (.primeCut 3 185
                                    (.primeCut 3 183
                                      (.range)
                                      (.composite))
                                    (.range)))
                                (.range))))))
                      (.range))
                    (.expCut 1 2
                      (.expCut 2 1
                        (.range)
                        (.primeCut 3 379
                          (.primeCut 3 283
                            (.primeCut 3 235
                              (.primeCut 3 211
                                (.expCut 2 2
                                  (.range)
                                  (.primeCut 3 199
                                    (.range)
                                    (.primeCut 3 205
                                      (.primeCut 3 203
                                        (.primeCut 3 201
                                          (.composite)
                                          (.range))
                                        (.range))
                                      (.range))))
                                (.range))
                              (.range))
                            (.range))
                          (.range)))
                      (.expCut 2 1
                        (.primeCut 3 379
                          (.primeCut 3 283
                            (.expCut 1 3
                              (.primeCut 3 235
                                (.primeCut 3 211
                                  (.range)
                                  (.primeCut 3 223
                                    (.range)
                                    (.range)))
                                (.range))
                              (.range))
                            (.expCut 1 3
                              (.range)
                              (.primeCut 3 331
                                (.primeCut 3 307
                                  (.range)
                                  (.expCut 1 4
                                    (.primeCut 3 319
                                      (.primeCut 3 313
                                        (.range)
                                        (.primeCut 3 317
                                          (.primeCut 3 315
                                            (.composite)
                                            (.range))
                                          (.range)))
                                      (.range))
                                    (.range)))
                                (.primeCut 3 355
                                  (.expCut 1 4
                                    (.range)
                                    (.primeCut 3 343
                                      (.primeCut 3 337
                                        (.range)
                                        (.primeCut 3 341
                                          (.range)
                                          (.composite)))
                                      (.primeCut 3 349
                                        (.expCut 1 5
                                          (.range)
                                          (.primeCut 3 347
                                            (.range)
                                            (.expCut 1 6
                                              (.expCut 3 1
                                                (.range)
                                                (.range))
                                              (.range))))
                                        (.range))))
                                  (.range)))))
                          (.range))
                        (.range))))
                  (.primeCut 3 187
                    (.range)
                    (.expCut 1 2
                      (.expCut 2 1
                        (.primeCut 3 379
                          (.range)
                          (.expCut 0 4
                            (.primeCut 3 763
                              (.primeCut 3 571
                                (.primeCut 3 475
                                  (.primeCut 3 427
                                    (.primeCut 3 403
                                      (.primeCut 3 391
                                        (.primeCut 3 385
                                          (.range)
                                          (.primeCut 3 389
                                            (.primeCut 3 387
                                              (.composite)
                                              (.range))
                                            (.range)))
                                        (.range))
                                      (.range))
                                    (.range))
                                  (.range))
                                (.range))
                              (.range))
                            (.range)))
                        (.range))
                      (.range))))))))
        (.composite))
      (.range)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree9_valid : certify ⟨⟨3,3,2,0⟩, ⟨5,7,1,0⟩, ⟨7,15,1,0⟩, ⟨9,0,1,0⟩⟩ intervalTree9 = true := by
  decide +kernel

private def intervalTree7 : Search :=
  .expCut 0 1 intervalTree8 intervalTree9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree7_valid : certify ⟨⟨3,3,1,0⟩, ⟨5,7,1,0⟩, ⟨7,15,1,0⟩, ⟨9,0,1,0⟩⟩ intervalTree7 = true := by
  simp only [intervalTree7, certify, Bool.and_eq_true]
  exact ⟨intervalTree8_valid,intervalTree9_valid⟩

private def intervalTree11 : Search :=
  .composite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree11_valid : certify ⟨⟨3,3,1,0⟩, ⟨9,9,1,0⟩, ⟨11,15,1,0⟩, ⟨13,0,1,0⟩⟩ intervalTree11 = true := by
  decide +kernel

private def intervalTree12 : Search :=
  .range

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree12_valid : certify ⟨⟨3,3,1,0⟩, ⟨11,11,1,0⟩, ⟨13,15,1,0⟩, ⟨15,0,1,0⟩⟩ intervalTree12 = true := by
  decide +kernel

private def intervalTree10 : Search :=
  .primeCut 1 9 intervalTree11 intervalTree12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree10_valid : certify ⟨⟨3,3,1,0⟩, ⟨9,11,1,0⟩, ⟨11,15,1,0⟩, ⟨13,0,1,0⟩⟩ intervalTree10 = true := by
  simp only [intervalTree10, certify, Bool.and_eq_true]
  exact ⟨⟨by decide,intervalTree11_valid⟩,intervalTree12_valid⟩

private def intervalTree6 : Search :=
  .primeCut 1 7 intervalTree7 intervalTree10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree6_valid : certify ⟨⟨3,3,1,0⟩, ⟨5,11,1,0⟩, ⟨7,15,1,0⟩, ⟨9,0,1,0⟩⟩ intervalTree6 = true := by
  simp only [intervalTree6, certify, Bool.and_eq_true]
  exact ⟨⟨by decide,intervalTree7_valid⟩,intervalTree10_valid⟩

private def intervalTree15 : Search :=
  .range

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree15_valid : certify ⟨⟨3,3,1,1⟩, ⟨5,7,1,0⟩, ⟨17,0,1,0⟩, ⟨19,0,1,0⟩⟩ intervalTree15 = true := by
  decide +kernel

private def intervalTree16 : Search :=
  .primeCut 1 5
  (.primeCut 2 35
    (.primeCut 3 39
      (.expCut 1 1
        (.expCut 0 2
          (.range)
          (.primeCut 2 25
            (.primeCut 3 29
              (.primeCut 2 21
                (.primeCut 3 23
                  (.expCut 0 3
                    (.range)
                    (.primeCut 2 19
                      (.primeCut 3 21
                        (.primeCut 2 17
                          (.primeCut 3 19
                            (.expCut 0 4
                              (.expCut 2 1
                                (.expCut 3 1
                                  (.range)
                                  (.range))
                                (.range))
                              (.range))
                            (.composite))
                          (.range))
                        (.range))
                      (.range)))
                  (.range))
                (.range))
              (.range))
            (.range)))
        (.expCut 0 2
          (.primeCut 2 25
            (.primeCut 3 29
              (.primeCut 2 21
                (.primeCut 3 23
                  (.primeCut 2 19
                    (.primeCut 3 21
                      (.primeCut 2 17
                        (.primeCut 3 19
                          (.expCut 1 2
                            (.expCut 2 1
                              (.expCut 3 1
                                (.range)
                                (.range))
                              (.range))
                            (.range))
                          (.composite))
                        (.composite))
                      (.expCut 1 2
                        (.range)
                        (.primeCut 2 17
                          (.expCut 2 1
                            (.range)
                            (.expCut 3 1
                              (.expCut 1 3
                                (.range)
                                (.range))
                              (.range)))
                          (.range))))
                    (.range))
                  (.range))
                (.range))
              (.range))
            (.range))
          (.primeCut 2 25
            (.primeCut 3 29
              (.primeCut 3 23
                (.range)
                (.primeCut 2 21
                  (.primeCut 2 19
                    (.range)
                    (.composite))
                  (.primeCut 2 23
                    (.expCut 0 3
                      (.expCut 1 2
                        (.primeCut 3 27
                          (.primeCut 3 25
                            (.composite)
                            (.range))
                          (.range))
                        (.primeCut 3 27
                          (.range)
                          (.expCut 2 1
                            (.expCut 1 3
                              (.range)
                              (.expCut 3 1
                                (.range)
                                (.range)))
                            (.expCut 1 3
                              (.expCut 3 1
                                (.range)
                                (.range))
                              (.range)))))
                      (.expCut 1 2
                        (.primeCut 3 27
                          (.range)
                          (.expCut 0 4
                            (.expCut 2 1
                              (.expCut 3 1
                                (.range)
                                (.range))
                              (.range))
                            (.range)))
                        (.range)))
                    (.composite))))
              (.primeCut 2 21
                (.primeCut 2 19
                  (.expCut 0 3
                    (.expCut 1 2
                      (.primeCut 3 35
                        (.primeCut 2 17
                          (.range)
                          (.primeCut 3 33
                            (.expCut 2 1
                              (.range)
                              (.primeCut 3 31
                                (.range)
                                (.range)))
                            (.range)))
                        (.primeCut 2 17
                          (.expCut 2 1
                            (.range)
                            (.range))
                          (.range)))
                      (.primeCut 3 35
                        (.range)
                        (.primeCut 2 17
                          (.range)
                          (.expCut 2 1
                            (.primeCut 3 37
                              (.expCut 1 3
                                (.expCut 3 1
                                  (.range)
                                  (.range))
                                (.range))
                              (.composite))
                            (.range)))))
                    (.expCut 1 2
                      (.primeCut 3 35
                        (.range)
                        (.primeCut 3 37
                          (.range)
                          (.composite)))
                      (.range)))
                  (.composite))
                (.primeCut 2 23
                  (.expCut 0 3
                    (.expCut 1 2
                      (.range)
                      (.primeCut 3 35
                        (.primeCut 3 33
                          (.primeCut 3 31
                            (.expCut 2 1
                              (.range)
                              (.expCut 1 3
                                (.range)
                                (.expCut 3 1
                                  (.range)
                                  (.expCut 1 4
                                    (.range)
                                    (.range)))))
                            (.range))
                          (.range))
                        (.range)))
                    (.expCut 1 2
                      (.primeCut 3 35
                        (.primeCut 3 33
                          (.primeCut 3 31
                            (.expCut 0 4
                              (.expCut 2 1
                                (.range)
                                (.expCut 3 1
                                  (.range)
                                  (.range)))
                              (.range))
                            (.composite))
                          (.composite))
                        (.range))
                      (.primeCut 3 35
                        (.range)
                        (.expCut 0 4
                          (.primeCut 3 37
                            (.expCut 2 1
                              (.expCut 1 3
                                (.range)
                                (.range))
                              (.range))
                            (.composite))
                          (.range)))))
                  (.composite))))
            (.expCut 0 3
              (.range)
              (.primeCut 2 31
                (.primeCut 2 29
                  (.primeCut 2 27
                    (.composite)
                    (.expCut 1 2
                      (.range)
                      (.primeCut 3 35
                        (.expCut 0 4
                          (.range)
                          (.primeCut 3 33
                            (.primeCut 3 31
                              (.expCut 1 3
                                (.expCut 0 5
                                  (.expCut 2 1
                                    (.range)
                                    (.expCut 3 1
                                      (.range)
                                      (.range)))
                                  (.expCut 2 1
                                    (.expCut 3 1
                                      (.range)
                                      (.range))
                                    (.range)))
                                (.expCut 0 5
                                  (.expCut 2 1
                                    (.expCut 3 1
                                      (.range)
                                      (.range))
                                    (.range))
                                  (.range)))
                              (.composite))
                            (.range)))
                        (.range))))
                  (.range))
                (.range))))))
      (.expCut 1 1
        (.range)
        (.expCut 0 2
          (.range)
          (.primeCut 2 25
            (.primeCut 3 83
              (.primeCut 2 21
                (.primeCut 2 19
                  (.primeCut 3 61
                    (.expCut 0 3
                      (.primeCut 3 51
                        (.expCut 1 2
                          (.primeCut 2 17
                            (.primeCut 3 45
                              (.expCut 2 1
                                (.range)
                                (.primeCut 3 43
                                  (.primeCut 3 41
                                    (.expCut 3 1
                                      (.range)
                                      (.range))
                                    (.range))
                                  (.range)))
                              (.range))
                            (.range))
                          (.primeCut 2 17
                            (.primeCut 3 45
                              (.range)
                              (.expCut 2 1
                                (.primeCut 3 49
                                  (.expCut 1 3
                                    (.primeCut 3 47
                                      (.expCut 3 1
                                        (.range)
                                        (.range))
                                      (.range))
                                    (.range))
                                  (.range))
                                (.range)))
                            (.primeCut 3 45
                              (.expCut 2 1
                                (.range)
                                (.primeCut 3 43
                                  (.expCut 1 3
                                    (.primeCut 3 41
                                      (.expCut 3 1
                                        (.range)
                                        (.range))
                                      (.range))
                                    (.primeCut 3 41
                                      (.range)
                                      (.expCut 3 1
                                        (.expCut 1 4
                                          (.range)
                                          (.expCut 2 2
                                            (.range)
                                            (.range)))
                                        (.range))))
                                  (.range)))
                              (.range))))
                        (.expCut 1 2
                          (.range)
                          (.primeCut 2 17
                            (.expCut 2 1
                              (.range)
                              (.primeCut 3 57
                                (.expCut 1 3
                                  (.primeCut 3 55
                                    (.primeCut 3 53
                                      (.range)
                                      (.composite))
                                    (.range))
                                  (.range))
                                (.expCut 1 3
                                  (.range)
                                  (.primeCut 3 59
                                    (.expCut 1 4
                                      (.expCut 3 1
                                        (.expCut 2 2
                                          (.range)
                                          (.range))
                                        (.range))
                                      (.range))
                                    (.expCut 1 4
                                      (.range)
                                      (.expCut 3 1
                                        (.range)
                                        (.expCut 2 2
                                          (.range)
                                          (.range))))))))
                            (.range))))
                      (.primeCut 3 51
                        (.expCut 1 2
                          (.primeCut 2 17
                            (.primeCut 3 45
                              (.range)
                              (.primeCut 3 49
                                (.range)
                                (.composite)))
                            (.primeCut 3 45
                              (.primeCut 3 43
                                (.expCut 0 4
                                  (.expCut 2 1
                                    (.range)
                                    (.range))
                                  (.range))
                                (.composite))
                              (.expCut 0 4
                                (.range)
                                (.primeCut 3 49
                                  (.expCut 2 1
                                    (.expCut 0 5
                                      (.range)
                                      (.primeCut 3 47
                                        (.expCut 0 6
                                          (.range)
                                          (.expCut 3 1
                                            (.range)
                                            (.range)))
                                        (.range)))
                                    (.range))
                                  (.composite)))))
                          (.range))
                        (.expCut 1 2
                          (.primeCut 2 17
                            (.expCut 0 4
                              (.expCut 2 1
                                (.range)
                                (.primeCut 3 57
                                  (.range)
                                  (.primeCut 3 59
                                    (.range)
                                    (.expCut 3 1
                                      (.expCut 2 2
                                        (.range)
                                        (.range))
                                      (.range)))))
                              (.expCut 2 1
                                (.primeCut 3 57
                                  (.range)
                                  (.expCut 0 5
                                    (.primeCut 3 59
                                      (.range)
                                      (.range))
                                    (.range)))
                                (.range)))
                            (.expCut 0 4
                              (.range)
                              (.expCut 2 1
                                (.range)
                                (.primeCut 3 57
                                  (.expCut 0 5
                                    (.range)
                                    (.primeCut 3 55
                                      (.primeCut 3 53
                                        (.expCut 0 6
                                          (.expCut 3 1
                                            (.range)
                                            (.expCut 2 2
                                              (.range)
                                              (.range)))
                                          (.expCut 3 1
                                            (.expCut 2 2
                                              (.expCut 0 7
                                                (.range)
                                                (.expCut 0 8
                                                  (.range)
                                                  (.range)))
                                              (.range))
                                            (.range)))
                                        (.range))
                                      (.range)))
                                  (.range)))))
                          (.primeCut 2 17
                            (.range)
                            (.expCut 0 4
                              (.expCut 2 1
                                (.primeCut 3 57
                                  (.primeCut 3 55
                                    (.expCut 1 3
                                      (.primeCut 3 53
                                        (.expCut 3 1
                                          (.range)
                                          (.range))
                                        (.range))
                                      (.range))
                                    (.composite))
                                  (.range))
                                (.primeCut 3 57
                                  (.range)
                                  (.expCut 1 3
                                    (.primeCut 3 59
                                      (.range)
                                      (.expCut 3 1
                                        (.expCut 2 2
                                          (.range)
                                          (.range))
                                        (.range)))
                                    (.range))))
                              (.range))))))
                    (.expCut 0 3
                      (.range)
                      (.expCut 1 2
                        (.primeCut 2 17
                          (.expCut 0 4
                            (.range)
                            (.primeCut 3 73
                              (.expCut 2 1
                                (.primeCut 3 67
                                  (.expCut 0 5
                                    (.range)
                                    (.primeCut 3 65
                                      (.primeCut 3 63
                                        (.composite)
                                        (.composite))
                                      (.range)))
                                  (.range))
                                (.range))
                              (.expCut 2 1
                                (.range)
                                (.expCut 0 5
                                  (.primeCut 3 79
                                    (.primeCut 3 77
                                      (.primeCut 3 75
                                        (.composite)
                                        (.range))
                                      (.range))
                                    (.range))
                                  (.primeCut 3 79
                                    (.primeCut 3 77
                                      (.range)
                                      (.expCut 0 6
                                        (.expCut 2 2
                                          (.expCut 3 1
                                            (.range)
                                            (.range))
                                          (.range))
                                        (.range)))
                                    (.primeCut 3 81
                                      (.composite)
                                      (.expCut 0 6
                                        (.range)
                                        (.expCut 2 2
                                          (.range)
                                          (.expCut 3 1
                                            (.expCut 0 7
                                              (.range)
                                              (.expCut 0 8
                                                (.range)
                                                (.range)))
                                            (.range))))))))))
                          (.range))
                        (.primeCut 2 17
                          (.expCut 0 4
                            (.primeCut 3 73
                              (.range)
                              (.expCut 2 1
                                (.expCut 1 3
                                  (.primeCut 3 79
                                    (.primeCut 3 77
                                      (.primeCut 3 75
                                        (.range)
                                        (.range))
                                      (.range))
                                    (.range))
                                  (.range))
                                (.range)))
                            (.range))
                          (.expCut 0 4
                            (.primeCut 3 73
                              (.expCut 2 1
                                (.range)
                                (.expCut 1 3
                                  (.range)
                                  (.primeCut 3 67
                                    (.primeCut 3 65
                                      (.range)
                                      (.expCut 1 4
                                        (.expCut 3 1
                                          (.range)
                                          (.expCut 2 2
                                            (.range)
                                            (.range)))
                                        (.range)))
                                    (.primeCut 3 71
                                      (.primeCut 3 69
                                        (.composite)
                                        (.range))
                                      (.range)))))
                              (.range))
                            (.primeCut 3 73
                              (.expCut 2 1
                                (.primeCut 3 67
                                  (.expCut 1 3
                                    (.expCut 0 5
                                      (.range)
                                      (.primeCut 3 65
                                        (.primeCut 3 63
                                          (.range)
                                          (.composite))
                                        (.expCut 0 6
                                          (.range)
                                          (.expCut 3 1
                                            (.range)
                                            (.range)))))
                                    (.expCut 0 5
                                      (.primeCut 3 65
                                        (.range)
                                        (.expCut 1 4
                                          (.expCut 3 1
                                            (.range)
                                            (.range))
                                          (.range)))
                                      (.range)))
                                  (.expCut 1 3
                                    (.range)
                                    (.expCut 0 5
                                      (.range)
                                      (.primeCut 3 71
                                        (.expCut 0 6
                                          (.primeCut 3 69
                                            (.range)
                                            (.expCut 1 4
                                              (.expCut 3 1
                                                (.range)
                                                (.range))
                                              (.range)))
                                          (.range))
                                        (.expCut 0 6
                                          (.expCut 1 4
                                            (.range)
                                            (.expCut 3 1
                                              (.range)
                                              (.range)))
                                          (.expCut 1 4
                                            (.expCut 3 1
                                              (.expCut 0 7
                                                (.range)
                                                (.expCut 0 8
                                                  (.range)
                                                  (.range)))
                                              (.range))
                                            (.range)))))))
                                (.range))
                              (.expCut 2 1
                                (.expCut 1 3
                                  (.range)
                                  (.expCut 0 5
                                    (.range)
                                    (.primeCut 3 79
                                      (.primeCut 3 77
                                        (.primeCut 3 75
                                          (.composite)
                                          (.range))
                                        (.range))
                                      (.range))))
                                (.expCut 1 3
                                  (.expCut 0 5
                                    (.range)
                                    (.primeCut 3 79
                                      (.primeCut 3 77
                                        (.range)
                                        (.expCut 0 6
                                          (.expCut 3 1
                                            (.expCut 2 2
                                              (.range)
                                              (.range))
                                            (.range))
                                          (.range)))
                                      (.expCut 0 6
                                        (.range)
                                        (.primeCut 3 81
                                          (.composite)
                                          (.expCut 0 7
                                            (.range)
                                            (.expCut 2 2
                                              (.range)
                                              (.expCut 3 1
                                                (.range)
                                                (.expCut 0 8
                                                  (.range)
                                                  (.range)))))))))
                                  (.expCut 0 5
                                    (.primeCut 3 79
                                      (.range)
                                      (.primeCut 3 81
                                        (.composite)
                                        (.expCut 1 4
                                          (.range)
                                          (.expCut 2 2
                                            (.expCut 3 1
                                              (.range)
                                              (.range))
                                            (.range)))))
                                    (.range))))))))))
                  (.composite))
                (.primeCut 3 61
                  (.expCut 0 3
                    (.range)
                    (.primeCut 3 51
                      (.expCut 1 2
                        (.range)
                        (.primeCut 2 23
                          (.primeCut 3 45
                            (.primeCut 3 43
                              (.expCut 0 4
                                (.expCut 2 1
                                  (.range)
                                  (.expCut 1 3
                                    (.range)
                                    (.primeCut 3 41
                                      (.expCut 3 1
                                        (.range)
                                        (.range))
                                      (.range))))
                                (.expCut 2 1
                                  (.expCut 1 3
                                    (.expCut 0 5
                                      (.range)
                                      (.primeCut 3 41
                                        (.range)
                                        (.range)))
                                    (.expCut 0 5
                                      (.primeCut 3 41
                                        (.range)
                                        (.expCut 3 1
                                          (.range)
                                          (.expCut 1 4
                                            (.range)
                                            (.range))))
                                      (.range)))
                                  (.expCut 1 3
                                    (.expCut 0 5
                                      (.primeCut 3 41
                                        (.range)
                                        (.expCut 3 1
                                          (.range)
                                          (.range)))
                                      (.range))
                                    (.range))))
                              (.composite))
                            (.expCut 0 4
                              (.range)
                              (.expCut 2 1
                                (.range)
                                (.primeCut 3 49
                                  (.expCut 1 3
                                    (.range)
                                    (.primeCut 3 47
                                      (.expCut 0 5
                                        (.expCut 3 1
                                          (.range)
                                          (.expCut 1 4
                                            (.range)
                                            (.expCut 2 2
                                              (.range)
                                              (.expCut 1 5
                                                (.range)
                                                (.range)))))
                                        (.range))
                                      (.composite)))
                                  (.range)))))
                          (.composite)))
                      (.range)))
                  (.range)))
              (.primeCut 2 21
                (.expCut 0 3
                  (.range)
                  (.primeCut 2 19
                    (.expCut 1 2
                      (.range)
                      (.primeCut 3 171
                        (.primeCut 2 17
                          (.primeCut 3 127
                            (.expCut 0 4
                              (.primeCut 3 105
                                (.expCut 2 1
                                  (.primeCut 3 95
                                    (.expCut 1 3
                                      (.range)
                                      (.primeCut 3 89
                                        (.primeCut 3 87
                                          (.primeCut 3 85
                                            (.composite)
                                            (.composite))
                                          (.range))
                                        (.range)))
                                    (.range))
                                  (.primeCut 3 95
                                    (.range)
                                    (.expCut 1 3
                                      (.primeCut 3 101
                                        (.range)
                                        (.expCut 2 2
                                          (.range)
                                          (.primeCut 3 103
                                            (.range)
                                            (.range))))
                                      (.range))))
                                (.expCut 2 1
                                  (.range)
                                  (.expCut 1 3
                                    (.range)
                                    (.primeCut 3 117
                                      (.primeCut 3 111
                                        (.range)
                                        (.primeCut 3 115
                                          (.range)
                                          (.composite)))
                                      (.primeCut 3 123
                                        (.primeCut 3 121
                                          (.primeCut 3 119
                                            (.composite)
                                            (.composite))
                                          (.composite))
                                        (.range))))))
                              (.expCut 2 1
                                (.primeCut 3 105
                                  (.primeCut 3 95
                                    (.range)
                                    (.expCut 1 3
                                      (.expCut 0 5
                                        (.primeCut 3 101
                                          (.primeCut 3 99
                                            (.primeCut 3 97
                                              (.expCut 3 1
                                                (.range)
                                                (.range))
                                              (.range))
                                            (.range))
                                          (.range))
                                        (.range))
                                      (.range)))
                                  (.expCut 1 3
                                    (.primeCut 3 117
                                      (.expCut 0 5
                                        (.range)
                                        (.primeCut 3 111
                                          (.expCut 0 6
                                            (.range)
                                            (.primeCut 3 109
                                              (.primeCut 3 107
                                                (.range)
                                                (.expCut 0 7
                                                  (.expCut 3 1
                                                    (.range)
                                                    (.range))
                                                  (.range)))
                                              (.composite)))
                                          (.range)))
                                      (.range))
                                    (.primeCut 3 117
                                      (.expCut 0 5
                                        (.primeCut 3 111
                                          (.primeCut 3 109
                                            (.range)
                                            (.composite))
                                          (.expCut 1 4
                                            (.range)
                                            (.primeCut 3 115
                                              (.primeCut 3 113
                                                (.expCut 3 1
                                                  (.expCut 1 5
                                                    (.range)
                                                    (.range))
                                                  (.range))
                                                (.range))
                                              (.range))))
                                        (.range))
                                      (.expCut 0 5
                                        (.range)
                                        (.primeCut 3 123
                                          (.primeCut 3 121
                                            (.range)
                                            (.composite))
                                          (.primeCut 3 125
                                            (.composite)
                                            (.expCut 0 6
                                              (.expCut 1 4
                                                (.range)
                                                (.expCut 3 1
                                                  (.expCut 1 5
                                                    (.range)
                                                    (.expCut 1 6
                                                      (.range)
                                                      (.range)))
                                                  (.range)))
                                              (.expCut 1 4
                                                (.expCut 0 7
                                                  (.expCut 3 1
                                                    (.range)
                                                    (.range))
                                                  (.range))
                                                (.range)))))))))
                                (.range)))
                            (.expCut 0 4
                              (.range)
                              (.expCut 2 1
                                (.primeCut 3 149
                                  (.expCut 1 3
                                    (.range)
                                    (.expCut 0 5
                                      (.range)
                                      (.primeCut 3 139
                                        (.expCut 0 6
                                          (.range)
                                          (.primeCut 3 133
                                            (.primeCut 3 131
                                              (.expCut 1 4
                                                (.primeCut 3 129
                                                  (.composite)
                                                  (.range))
                                                (.range))
                                              (.composite))
                                            (.expCut 1 4
                                              (.range)
                                              (.primeCut 3 137
                                                (.primeCut 3 135
                                                  (.composite)
                                                  (.range))
                                                (.range)))))
                                        (.range))))
                                  (.range))
                                (.expCut 1 3
                                  (.primeCut 3 149
                                    (.expCut 0 5
                                      (.primeCut 3 139
                                        (.range)
                                        (.primeCut 3 145
                                          (.primeCut 3 143
                                            (.primeCut 3 141
                                              (.composite)
                                              (.composite))
                                            (.composite))
                                          (.range)))
                                      (.range))
                                    (.expCut 0 5
                                      (.range)
                                      (.primeCut 3 161
                                        (.range)
                                        (.expCut 0 6
                                          (.primeCut 3 167
                                            (.expCut 2 2
                                              (.range)
                                              (.primeCut 3 165
                                                (.range)
                                                (.expCut 3 1
                                                  (.range)
                                                  (.range))))
                                            (.range))
                                          (.primeCut 3 167
                                            (.range)
                                            (.primeCut 3 169
                                              (.range)
                                              (.composite)))))))
                                  (.range)))))
                          (.primeCut 3 127
                            (.expCut 0 4
                              (.range)
                              (.primeCut 3 105
                                (.expCut 2 1
                                  (.range)
                                  (.primeCut 3 95
                                    (.expCut 1 3
                                      (.range)
                                      (.expCut 0 5
                                        (.range)
                                        (.primeCut 3 89
                                          (.primeCut 3 87
                                            (.range)
                                            (.expCut 0 6
                                              (.expCut 1 4
                                                (.expCut 2 2
                                                  (.range)
                                                  (.expCut 3 1
                                                    (.range)
                                                    (.range)))
                                                (.range))
                                              (.range)))
                                          (.primeCut 3 93
                                            (.primeCut 3 91
                                              (.composite)
                                              (.composite))
                                            (.composite)))))
                                    (.range)))
                                (.range)))
                            (.range)))
                        (.primeCut 2 17
                          (.primeCut 3 347
                            (.expCut 0 4
                              (.range)
                              (.expCut 2 1
                                (.range)
                                (.primeCut 3 259
                                  (.primeCut 3 215
                                    (.expCut 1 3
                                      (.expCut 0 5
                                        (.range)
                                        (.primeCut 3 193
                                          (.primeCut 3 183
                                            (.expCut 0 6
                                              (.range)
                                              (.primeCut 3 177
                                                (.primeCut 3 175
                                                  (.expCut 2 2
                                                    (.expCut 0 7
                                                      (.range)
                                                      (.primeCut 3 173
                                                        (.expCut 0 8
                                                          (.expCut 3 1
                                                            (.range)
                                                            (.range))
                                                          (.range))
                                                        (.composite)))
                                                    (.range))
                                                  (.composite))
                                                (.expCut 2 2
                                                  (.range)
                                                  (.expCut 0 7
                                                    (.range)
                                                    (.primeCut 3 181
                                                      (.primeCut 3 179
                                                        (.expCut 0 8
                                                          (.expCut 3 1
                                                            (.expCut 2 3
                                                              (.range)
                                                              (.range))
                                                            (.range))
                                                          (.range))
                                                        (.expCut 0 8
                                                          (.range)
                                                          (.expCut 3 1
                                                            (.range)
                                                            (.expCut 0 9
                                                              (.expCut 2 3
                                                                (.range)
                                                                (.range))
                                                              (.range)))))
                                                      (.range))))))
                                            (.range))
                                          (.range)))
                                      (.expCut 0 5
                                        (.primeCut 3 193
                                          (.primeCut 3 183
                                            (.expCut 1 4
                                              (.primeCut 3 177
                                                (.expCut 2 2
                                                  (.range)
                                                  (.range))
                                                (.range))
                                              (.primeCut 3 177
                                                (.range)
                                                (.expCut 2 2
                                                  (.primeCut 3 181
                                                    (.expCut 1 5
                                                      (.primeCut 3 179
                                                        (.range)
                                                        (.range))
                                                      (.range))
                                                    (.range))
                                                  (.range))))
                                            (.expCut 1 4
                                              (.range)
                                              (.primeCut 3 189
                                                (.expCut 2 2
                                                  (.range)
                                                  (.primeCut 3 187
                                                    (.primeCut 3 185
                                                      (.range)
                                                      (.composite))
                                                    (.composite)))
                                                (.range))))
                                          (.range))
                                        (.primeCut 3 193
                                          (.range)
                                          (.expCut 0 6
                                            (.expCut 1 4
                                              (.primeCut 3 205
                                                (.primeCut 3 199
                                                  (.range)
                                                  (.primeCut 3 203
                                                    (.range)
                                                    (.composite)))
                                                (.expCut 2 2
                                                  (.range)
                                                  (.primeCut 3 211
                                                    (.range)
                                                    (.primeCut 3 213
                                                      (.composite)
                                                      (.range)))))
                                              (.range))
                                            (.range)))))
                                    (.expCut 1 3
                                      (.range)
                                      (.expCut 0 5
                                        (.range)
                                        (.primeCut 3 237
                                          (.expCut 0 6
                                            (.expCut 1 4
                                              (.range)
                                              (.primeCut 3 227
                                                (.primeCut 3 221
                                                  (.expCut 2 2
                                                    (.primeCut 3 219
                                                      (.primeCut 3 217
                                                        (.composite)
                                                        (.composite))
                                                      (.range))
                                                    (.range))
                                                  (.expCut 2 2
                                                    (.range)
                                                    (.primeCut 3 225
                                                      (.primeCut 3 223
                                                        (.range)
                                                        (.composite))
                                                      (.expCut 1 5
                                                        (.range)
                                                        (.expCut 3 1
                                                          (.expCut 1 6
                                                            (.expCut 2 3
                                                              (.range)
                                                              (.range))
                                                            (.range))
                                                          (.range))))))
                                                (.expCut 2 2
                                                  (.range)
                                                  (.primeCut 3 233
                                                    (.primeCut 3 231
                                                      (.expCut 1 5
                                                        (.range)
                                                        (.primeCut 3 229
                                                          (.expCut 3 1
                                                            (.range)
                                                            (.expCut 1 6
                                                              (.range)
                                                              (.expCut 2 3
                                                                (.range)
                                                                (.range))))
                                                          (.range)))
                                                      (.range))
                                                    (.range)))))
                                            (.primeCut 3 227
                                              (.expCut 1 4
                                                (.primeCut 3 221
                                                  (.expCut 2 2
                                                    (.expCut 0 7
                                                      (.primeCut 3 219
                                                        (.primeCut 3 217
                                                          (.range)
                                                          (.range))
                                                        (.range))
                                                      (.range))
                                                    (.range))
                                                  (.expCut 2 2
                                                    (.expCut 0 7
                                                      (.range)
                                                      (.primeCut 3 225
                                                        (.primeCut 3 223
                                                          (.expCut 0 8
                                                            (.expCut 3 1
                                                              (.range)
                                                              (.range))
                                                            (.range))
                                                          (.composite))
                                                        (.range)))
                                                    (.expCut 0 7
                                                      (.primeCut 3 225
                                                        (.range)
                                                        (.expCut 3 1
                                                          (.expCut 2 3
                                                            (.range)
                                                            (.range))
                                                          (.range)))
                                                      (.range))))
                                                (.range))
                                              (.expCut 1 4
                                                (.expCut 2 2
                                                  (.range)
                                                  (.expCut 0 7
                                                    (.range)
                                                    (.primeCut 3 233
                                                      (.primeCut 3 231
                                                        (.range)
                                                        (.expCut 0 8
                                                          (.expCut 3 1
                                                            (.range)
                                                            (.range))
                                                          (.range)))
                                                      (.primeCut 3 235
                                                        (.composite)
                                                        (.range)))))
                                                (.expCut 2 2
                                                  (.expCut 0 7
                                                    (.primeCut 3 233
                                                      (.primeCut 3 231
                                                        (.primeCut 3 229
                                                          (.range)
                                                          (.composite))
                                                        (.expCut 1 5
                                                          (.range)
                                                          (.expCut 3 1
                                                            (.expCut 1 6
                                                              (.range)
                                                              (.range))
                                                            (.range))))
                                                      (.range))
                                                    (.primeCut 3 233
                                                      (.range)
                                                      (.primeCut 3 235
                                                        (.range)
                                                        (.composite))))
                                                  (.range)))))
                                          (.expCut 0 6
                                            (.range)
                                            (.expCut 1 4
                                              (.range)
                                              (.primeCut 3 249
                                                (.expCut 2 2
                                                  (.primeCut 3 243
                                                    (.expCut 0 7
                                                      (.range)
                                                      (.primeCut 3 241
                                                        (.expCut 1 5
                                                          (.expCut 0 8
                                                            (.range)
                                                            (.primeCut 3 239
                                                              (.expCut 3 1
                                                                (.range)
                                                                (.expCut 0 9
                                                                  (.range)
                                                                  (.range)))
                                                              (.range)))
                                                          (.expCut 0 8
                                                            (.primeCut 3 239
                                                              (.expCut 3 1
                                                                (.expCut 1 6
                                                                  (.range)
                                                                  (.range))
                                                                (.range))
                                                              (.range))
                                                            (.primeCut 3 239
                                                              (.range)
                                                              (.expCut 3 1
                                                                (.expCut 0 9
                                                                  (.expCut 1 6
                                                                    (.range)
                                                                    (.range))
                                                                  (.range))
                                                                (.range)))))
                                                        (.composite)))
                                                    (.range))
                                                  (.primeCut 3 243
                                                    (.expCut 0 7
                                                      (.primeCut 3 241
                                                        (.expCut 1 5
                                                          (.primeCut 3 239
                                                            (.range)
                                                            (.expCut 3 1
                                                              (.expCut 2 3
                                                                (.range)
                                                                (.range))
                                                              (.range)))
                                                          (.range))
                                                        (.composite))
                                                      (.range))
                                                    (.primeCut 3 247
                                                      (.primeCut 3 245
                                                        (.composite)
                                                        (.composite))
                                                      (.composite))))
                                                (.expCut 2 2
                                                  (.range)
                                                  (.expCut 0 7
                                                    (.range)
                                                    (.primeCut 3 255
                                                      (.primeCut 3 253
                                                        (.primeCut 3 251
                                                          (.expCut 1 5
                                                            (.expCut 0 8
                                                              (.range)
                                                              (.expCut 0 9
                                                                (.range)
                                                                (.expCut 3 1
                                                                  (.range)
                                                                  (.expCut 2 3
                                                                    (.expCut 0 10
                                                                      (.range)
                                                                      (.range))
                                                                    (.range)))))
                                                            (.expCut 0 8
                                                              (.expCut 3 1
                                                                (.expCut 1 6
                                                                  (.range)
                                                                  (.expCut 2 3
                                                                    (.range)
                                                                    (.range)))
                                                                (.range))
                                                              (.range)))
                                                          (.composite))
                                                        (.composite))
                                                      (.range)))))))))))
                                  (.range))))
                            (.range))
                          (.range))))
                    (.range)))
                (.range)))
            (.range)))))
    (.range))
  (.range)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree16_valid : certify ⟨⟨3,3,2,0⟩, ⟨5,7,1,0⟩, ⟨17,0,1,0⟩, ⟨19,0,1,0⟩⟩ intervalTree16 = true := by
  decide +kernel

private def intervalTree14 : Search :=
  .expCut 0 1 intervalTree15 intervalTree16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree14_valid : certify ⟨⟨3,3,1,0⟩, ⟨5,7,1,0⟩, ⟨17,0,1,0⟩, ⟨19,0,1,0⟩⟩ intervalTree14 = true := by
  simp only [intervalTree14, certify, Bool.and_eq_true]
  exact ⟨intervalTree15_valid,intervalTree16_valid⟩

private def intervalTree17 : Search :=
  .range

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree17_valid : certify ⟨⟨3,3,1,0⟩, ⟨9,11,1,0⟩, ⟨17,0,1,0⟩, ⟨19,0,1,0⟩⟩ intervalTree17 = true := by
  decide +kernel

private def intervalTree13 : Search :=
  .primeCut 1 7 intervalTree14 intervalTree17

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree13_valid : certify ⟨⟨3,3,1,0⟩, ⟨5,11,1,0⟩, ⟨17,0,1,0⟩, ⟨19,0,1,0⟩⟩ intervalTree13 = true := by
  simp only [intervalTree13, certify, Bool.and_eq_true]
  exact ⟨⟨by decide,intervalTree14_valid⟩,intervalTree17_valid⟩

private def intervalTree5 : Search :=
  .primeCut 2 15 intervalTree6 intervalTree13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree5_valid : certify ⟨⟨3,3,1,0⟩, ⟨5,11,1,0⟩, ⟨7,0,1,0⟩, ⟨9,0,1,0⟩⟩ intervalTree5 = true := by
  simp only [intervalTree5, certify, Bool.and_eq_true]
  exact ⟨⟨by decide,intervalTree6_valid⟩,intervalTree13_valid⟩

private def intervalTree18 : Search :=
  .range

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree18_valid : certify ⟨⟨5,5,1,0⟩, ⟨7,11,1,0⟩, ⟨9,0,1,0⟩, ⟨11,0,1,0⟩⟩ intervalTree18 = true := by
  decide +kernel

private def intervalTree4 : Search :=
  .primeCut 0 3 intervalTree5 intervalTree18

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree4_valid : certify ⟨⟨3,5,1,0⟩, ⟨5,11,1,0⟩, ⟨7,0,1,0⟩, ⟨9,0,1,0⟩⟩ intervalTree4 = true := by
  simp only [intervalTree4, certify, Bool.and_eq_true]
  exact ⟨⟨by decide,intervalTree5_valid⟩,intervalTree18_valid⟩

private def intervalTree19 : Search :=
  .range

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree19_valid : certify ⟨⟨3,5,1,0⟩, ⟨13,0,1,0⟩, ⟨15,0,1,0⟩, ⟨17,0,1,0⟩⟩ intervalTree19 = true := by
  decide +kernel

private def intervalTree3 : Search :=
  .primeCut 1 11 intervalTree4 intervalTree19

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree3_valid : certify ⟨⟨3,5,1,0⟩, ⟨5,0,1,0⟩, ⟨7,0,1,0⟩, ⟨9,0,1,0⟩⟩ intervalTree3 = true := by
  simp only [intervalTree3, certify, Bool.and_eq_true]
  exact ⟨⟨by decide,intervalTree4_valid⟩,intervalTree19_valid⟩

private def intervalTree20 : Search :=
  .range

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree20_valid : certify ⟨⟨7,7,1,0⟩, ⟨9,0,1,0⟩, ⟨11,0,1,0⟩, ⟨13,0,1,0⟩⟩ intervalTree20 = true := by
  decide +kernel

private def intervalTree2 : Search :=
  .primeCut 0 5 intervalTree3 intervalTree20

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree2_valid : certify ⟨⟨3,7,1,0⟩, ⟨5,0,1,0⟩, ⟨7,0,1,0⟩, ⟨9,0,1,0⟩⟩ intervalTree2 = true := by
  simp only [intervalTree2, certify, Bool.and_eq_true]
  exact ⟨⟨by decide,intervalTree3_valid⟩,intervalTree20_valid⟩

private def intervalTree21 : Search :=
  .range

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree21_valid : certify ⟨⟨9,0,1,0⟩, ⟨11,0,1,0⟩, ⟨13,0,1,0⟩, ⟨15,0,1,0⟩⟩ intervalTree21 = true := by
  decide +kernel

private def intervalTree1 : Search :=
  .primeCut 0 7 intervalTree2 intervalTree21

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem intervalTree1_valid : certify startingBox intervalTree1 = true := by
  simp only [intervalTree1, certify, Bool.and_eq_true]
  exact ⟨⟨by decide,intervalTree2_valid⟩,intervalTree21_valid⟩


private theorem fourProperties {n : ℕ} (ho : Odd n) (hc : cardDistinctFactors n = 4) :
    (sigma 1 n : ℚ) / n < 3 ∧ (sigma 1 n : ℚ) / n ≠ 2 := by
  let L := n.primeFactors.sort (· ≤ ·)
  have hn := ho.pos.ne'
  have hl : L.length = 4 := by simpa [L, ← support_card] using hc
  have order : L.Pairwise (· < ·) := by
    have hs : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hd : L.Pairwise (· ≠ ·) := Finset.sort_nodup _ _
    exact (hs.and hd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  obtain ⟨a,b,c,d,hL⟩ := List.length_eq_four.mp hl
  rw [hL] at order
  let p : Fin 4 → ℕ := ![a,b,c,d]
  let e : Fin 4 → ℕ := fun i => n.factorization (p i)
  have inL (i : Fin 4) : p i ∈ L := by
    rw [hL]
    fin_cases i <;> simp [p]
  have data (i : Fin 4) : (p i).Prime ∧ 3 ≤ p i ∧ p i % 2 = 1 ∧ 0 < e i := by
    have hp : p i ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (inL i)
    have pp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨lb,odd⟩ := prime_odd_floor ho hp
    exact ⟨pp,lb,odd,pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)⟩
  have ab : a < b := (List.pairwise_cons.mp order).1 b (by simp)
  have tail := (List.pairwise_cons.mp order).2
  have bc : b < c := (List.pairwise_cons.mp tail).1 c (by simp)
  have cd : c < d := (List.pairwise_cons.mp (List.pairwise_cons.mp tail).2).1 d (by simp)
  have oa : a % 2 = 1 := (data 0).2.2.1
  have ob : b % 2 = 1 := (data 1).2.2.1
  have oc : c % 2 = 1 := (data 2).2.2.1
  have od : d % 2 = 1 := (data 3).2.2.1
  have hs : Ascending p := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h
    · change a+2 ≤ b
      omega
    · change b+2 ≤ c
      omega
    · change c+2 ≤ d
      omega
  have box := startingBox_contains (data 0).2.1 (fun i => (data i).2.2.2) hs
  have hEq : (sigma 1 n : ℚ) / n = ∏ i, ratio (p i) (e i) := by
    rw [ratio_factorization_list hn]
    change (L.map (fun r => ratio r (n.factorization r))).prod = _
    rw [hL, Fin.prod_univ_four]
    simp [p,e,mul_assoc]
  rw [hEq]
  refine ⟨?_, certify_sound (fun i => ⟨(data i).1,(data i).2.2.1⟩) hs box intervalTree1_valid⟩
  have hb (i : Fin 4) : 1 < (startingBox i).pLo := by
    fin_cases i <;> decide
  have est := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => (ratio_pos (data i).1.pos).le) (fun i _ => ratio_le_boxHigh (box i) (hb i))
  refine est.trans_lt (show (∏ i, boxHigh (startingBox i)) < 3 from ?_)
  rw [Fin.prod_univ_four]
  decide +kernel

private theorem not_four_thirds {n : ℕ} (hn : 1 < n) (hc : 4 ≤ cardDistinctFactors n)
    (he : 3 * sigma 1 n = 4 * n) : False := by
  have hd : 3 ∣ 4*n := ⟨sigma 1 n,he.symm⟩
  have hn3 := ((by decide : Nat.Prime 3).dvd_mul.mp hd).resolve_left (by decide)
  obtain ⟨m,hm⟩ := hn3
  have h1 : 1 < m := by
    by_contra! le
    have m1 : m = 1 := by omega
    have n3 : n = 3 := by omega
    rw [n3, cardDistinctFactors_apply_prime (by decide : Nat.Prime 3)] at hc
    omega
  have mn : m < n := by omega
  have subset : ({1,m,n} : Finset ℕ) ⊆ n.divisors := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors.mpr ⟨⟨3,by omega⟩,by omega⟩
    · exact Nat.mem_divisors_self _ (by omega)
  have lower := Finset.sum_le_sum_of_subset (f := id) subset
  rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : m ≠ n)] at lower
  rw [ArithmeticFunction.sigma_apply] at he
  simp only [pow_one] at he
  change 1+(m+n) ≤ ∑ j ∈ n.divisors, j at lower
  omega

private theorem no_alpha_through_four {n : ℕ} (ho : Odd n) (hc : cardDistinctFactors n ≤ 4) :
    ¬ IsStrongAlpha n := by
  rintro ⟨hn,a,b,ha,hb,hab,he⟩
  have boundA : a ≤ 4 := (le_max_left a b).trans (hab.trans hc)
  have boundB : b ≤ 4 := (le_max_right a b).trans (hab.trans hc)
  have h1 : 1 < n := by
    by_contra! h
    have eq : n = 1 := by omega
    subst n
    rw [cardDistinctFactors_one] at hab
    omega
  obtain ⟨ltThree,neTwo⟩ := if hs : cardDistinctFactors n ≤ 3 then smallProperties ho hs
    else fourProperties ho (by omega)
  have hbq : (0:ℚ) < b := by positivity
  have hnq : (0:ℚ) < n := by positivity
  have heq : (sigma 1 n : ℚ)/n = (a:ℚ)/b := by
    apply (div_eq_div_iff hnq.ne' hbq.ne').2
    have h : (b:ℚ) * (sigma 1 n : ℚ) = (a:ℚ) * n := by exact_mod_cast he
    simpa [mul_comm] using h
  have hgt : (1:ℚ) < (sigma 1 n : ℚ)/n := by
    apply (lt_div_iff₀ hnq).2
    simpa using (show (n:ℚ) < sigma 1 n by exact_mod_cast sigma_gt_input h1)
  rw [heq] at hgt ltThree neTwo
  have baQ : (b:ℚ) < a := by simpa using (lt_div_iff₀ hbq).1 hgt
  have ba : b < a := by exact_mod_cast baQ
  have cases : (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨
      (a = 4 ∧ b = 1) ∨ (a = 4 ∧ b = 2) ∨ (a = 4 ∧ b = 3) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · norm_num at neTwo
  · norm_num at ltThree
  · have hh : 2 ∣ 3*n := ⟨_,he.symm⟩
    have hd := (Nat.prime_two.dvd_mul.mp hh).resolve_left (by decide)
    have hm := Nat.mod_eq_zero_of_dvd hd
    have := Nat.odd_iff.mp ho
    omega
  · norm_num at ltThree
  · norm_num at neTwo
  · exact not_four_thirds h1 ((le_max_left _ _).trans hab) he

/-- An odd perfect number with at least five distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 5 ≤ cardDistinctFactors n → sigma 1 n ≠ 2*n

/-- An odd strong-alpha number of other abundancy with at least five prime factors. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 5 ≤ cardDistinctFactors n →
  sigma 1 n ≠ 2*n → ¬ IsStrongAlpha n

theorem main : H1 → H2 → OMA.R_arxiv_1906_05798_R1.H2 := by
  intro h1 h2 n ho _
  by_cases h5 : 5 ≤ cardDistinctFactors n
  · exact h2 n ho h5 (h1 n ho h5)
  · exact no_alpha_through_four ho (by omega)

end OMA.R_arxiv_1906_05798_R1_H2_R2
