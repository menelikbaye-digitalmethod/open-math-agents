import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-! No candidate in this branch has just one repeated odd prime and a 2-adic exponent
divisible by 256. The finite prime table and supplier-forest bounds come from
#39881 and #44980, building on the forest argument of @computerfreak97. The
single-prime bound leaves three possible Fermat components. Their explicit divisors
contradict the unitary divisor product. For the divisor of F_9 see R. P. Brent,
“Factorization of the tenth Fermat number”, Math. Comp. 68 (1999), 429–451. -/

namespace OMA.Erdos1052SingletonFermat

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

lemma odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2*d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

/-- Every odd divisor of the unitary sum of one prime power divides the perfect number. -/
lemma component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

/-- The exact power of two in the exponent selects a Fermat number before the odd cofactor enters.
A prime divisor congruent to 2 modulo 3 must occur among the repeated primes. -/
lemma high_fermat_factor {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (ha : 128 ∣ padicValNat 2 n) (ha0 : padicValNat 2 n ≠ 0) :
    ∃ k t z : ℕ, 7 ≤ k ∧ Odd t ∧ padicValNat 2 n = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1 := by
  obtain ⟨k,t,ht,he⟩ := Nat.exists_eq_two_pow_mul_odd ha0
  have hk : 7 ≤ k := by
    by_contra! hsmall
    obtain ⟨u,hu⟩ := ht
    rw [he, hu] at ha
    interval_cases k <;> norm_num at ha <;> omega
  have hF3 : Nat.fermatNumber k % 3 = 2 := by
    obtain ⟨i,hi⟩ : ∃ i, k = i + 1 := ⟨k-1, by omega⟩
    have hpow : (2 : ℕ) ^ 2 ^ k % 3 = 1 := by
      rw [hi, pow_succ', pow_mul, Nat.pow_mod]
      norm_num
    unfold Nat.fermatNumber
    omega
  obtain ⟨z,hzp,hzF,hz3⟩ := exists_prime_mod3 _ hF3
  obtain ⟨b,hb⟩ := Nat.fermat_primeFactors_one_lt k z (by omega) hzp hzF
  have hpow : 8 ≤ (2:ℕ) ^ (k+2) := le_trans (by decide : 8 ≤ (2:ℕ)^3)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hzbig : 5 < z := by
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact hzp.ne_one hb
    have hbpos : 1 ≤ b := by omega
    have := Nat.mul_le_mul_right (2^(k+2)) hbpos
    simp only [one_mul] at this
    omega
  have hroot : z ∣ 2 ^ padicValNat 2 n + 1 := by
    have hmul := ht.nat_add_dvd_pow_add_pow ((2:ℕ) ^ 2 ^ k) 1
    rw [one_pow, ← pow_mul, ← he] at hmul
    exact hzF.trans hmul
  obtain ⟨K,K',P,hP,hK,-,-,E,hm⟩ := setup7 hn hS h2
  obtain ⟨-,hrootP,hsingle,-,-,-,-,-⟩ := facts hP hK E
  have hout (p : ℕ) (h : p < 25000) : p ∉ S := fun hs => absurd (hge p hs) (not_le.mpr h)
  have hfive : 5 ∈ P := (hm 5).mpr ⟨by norm_num,by decide,h5,hout 5 (by decide)⟩
  have hzS : z ∈ S := by
    by_contra hno
    have hzp' := hrootP z hzp (by omega) hno hroot
    have heq := hsingle 3 (by decide) (by decide) (hout 3 (by decide)) z hzp' 5 hfive
      (by omega : 3 ∣ z+1) (by decide)
    omega
  exact ⟨k,t,z,hk,ht,he,hzS,hz3,hzF,⟨b, by rw [hb, Nat.add_sub_cancel, mul_comm]⟩⟩

/- The singleton exclusion uses the supplier-forest bound of @computerfreak97
(LeftToSolve note 201774). It classifies every additional simple prime through
one billion, checks the attainable divisor ratios, and bounds all larger prime
factors. The finite computation is checked by the kernel. -/
lemma no_second_source {n p d r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hpr : p ≠ r) (hr : r.Prime) (hrn : r ∣ n)
    (hrsq : ¬ r^2 ∣ n) (hc : (s^2).Coprime 2) (hsr : s ∣ 1+r)
    (hssq : ¬ s^2 ∣ n) (hdiv : s ∣ p^d + 1) :
    n.factorization p % (2*d) ≠ d := by
  intro he
  obtain ⟨hpos,hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  have her : n.factorization r = 1 := by
    have hle := mt (hr.pow_dvd_iff_le_factorization hpos.ne').mpr hrsq
    have hge := hr.factorization_pos_of_dvd hpos.ne' hrn
    omega
  have hds : s ∣ 1 + p ^ n.factorization p := by
    rw [add_comm]
    exact hdiv.trans (odd_multiple_factor he)
  have hs : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hpos.ne'⟩, Nat.mem_primeFactors.mpr ⟨hr,hrn,hpos.ne'⟩⟩
  have hsub := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^n.factorization x) hs
  rw [Finset.prod_insert (by simpa using hpr), Finset.prod_singleton, her, pow_one, hprod] at hsub
  apply hssq
  apply hc.dvd_of_dvd_mul_left
  simpa only [pow_two] using (Nat.mul_dvd_mul hds hsr).trans hsub

namespace Window1052

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (smooth_recip)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18 (prod_one_add_le_inv_one_sub)

/-- The supplier-forest estimate of @computerfreak97 (note 201774). -/
theorem forestLeafBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
    (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
    (twice : ∀p∈I,2*g p≤p+1) {b : ℚ} (mass : ∑p∈P\I,2/((p:ℚ)+1)≤b) (small : b<1) :
    (∏p∈P,((p:ℚ)+1)/p)*(1-b)≤1 := by
  let wt (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  let pot (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  let cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let charge (p : ℕ) : ℚ := 2/((p:ℚ)+1)

  have wtPot {p : ℕ} (hp : 2 ≤ p) : wt p*pot p=cap p := by
    have pos : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
    simp only [wt,pot,cap]
    field_simp
  have supplierStep {c p : ℕ} (hc : 2 ≤ c) (sup : 2*c≤p+1) : cap p≤pot c := by
    have hh : 2 ≤ p := by omega
    have pc : (1:ℚ)<c := by exact_mod_cast (show 1<c by omega)
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    have h : 2*(c:ℚ)≤(p:ℚ)+1 := by exact_mod_cast sup
    apply (div_le_div_iff₀ (by linarith : 0<(p:ℚ)-1) (by linarith : 0<(c:ℚ)-1)).mpr
    nlinarith
  have oneLePot {p : ℕ} (hp : 2≤p) : 1≤pot p := by
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    exact (le_div_iff₀ (by linarith : 0<(p:ℚ)-1)).mpr (by linarith)
  have capNonnegative {p : ℕ} (hp : 2≤p) : 0≤cap p := by
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    unfold cap
    exact div_nonneg (by positivity) (by linarith)
  have forestBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
      (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
      (twice : ∀p∈I,2*g p≤p+1) :
      ∏p∈P,wt p ≤ ∏p∈P\I,cap p := by
    classical
    have eq : ∏p∈P,wt p*pot p = (∏p∈P,wt p)*(∏p∈P,pot p) := Finset.prod_mul_distrib
    have subProd : ∏p∈I,pot (g p) ≤ ∏p∈P,pot p := by
      rw [←Finset.prod_image inj]
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact child p hp
      · intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact (oneLePot (members _ (child p hp))).trans' zero_le_one
      · intro p hp _
        exact oneLePot (members p hp)
    have up : ∏p∈I,cap p ≤ ∏p∈I,pot (g p) := Finset.prod_le_prod
      (fun p hp=>capNonnegative (members p (sub hp))) (fun p hp=>supplierStep (members _ (child p hp)) (twice p hp))
    have tpos : 0<∏p∈P,pot p := Finset.prod_pos (fun p hp=>zero_lt_one.trans_le (oneLePot (members p hp)))
    have lpos : 0≤∏p∈P\I,cap p := Finset.prod_nonneg (fun p hp=>capNonnegative (members _ (Finset.mem_sdiff.mp hp).1))
    apply (mul_le_mul_iff_left₀ tpos).mp
    calc
      _ = ∏p∈P,cap p := by rw [←eq];exact Finset.prod_congr rfl (fun p hp=>wtPot (members p hp))
      _ = (∏p∈P\I,cap p)*(∏p∈I,cap p) := (Finset.prod_sdiff sub).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (up.trans subProd) lpos

  have complementProduct (T : Finset ℕ) (v : ℕ→ℚ)
      (nn : ∀x∈T,0≤v x) (ub : ∀x∈T,v x≤1) :
      1-∑x∈T,v x≤∏x∈T,(1-v x) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      have cond := ih (fun i hi=>nn i (Finset.mem_insert_of_mem hi)) (fun i hi=>ub i (Finset.mem_insert_of_mem hi))
      have u := ub x (Finset.mem_insert_self ..)
      have n := nn x (Finset.mem_insert_self ..)
      have sum := Finset.sum_nonneg (s:=T) (fun i hi=>nn i (Finset.mem_insert_of_mem hi))
      have bound := mul_le_mul_of_nonneg_left cond (sub_nonneg.mpr u)
      rw [Finset.sum_insert hx,Finset.prod_insert hx]
      nlinarith [mul_nonneg n sum]

  have leafBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
      (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
      (twice : ∀p∈I,2*g p≤p+1) {b : ℚ} (mass : ∑p∈P\I,charge p≤b) (small : b<1) :
      (∏p∈P,wt p)*(1-b)≤1 := by
    let T:=P\I
    have hin {p} (hp : p∈T) : 2≤p := members p (Finset.mem_sdiff.mp hp).1
    have low (p) (hp:p∈T) : 0≤charge p := by unfold charge;positivity
    have high (p) (hp:p∈T) : charge p≤1 := by
      have pp : (2:ℚ)≤p := by exact_mod_cast hin hp
      exact (div_le_one (by positivity : 0<(p:ℚ)+1)).mpr (by linarith)
    have inv (p) (hp:p∈T) : cap p*(1-charge p)=1 := by
      have pp : (2:ℚ)≤p := by exact_mod_cast hin hp
      unfold cap charge
      field_simp [show (p:ℚ)-1≠0 by linarith,show (p:ℚ)+1≠0 by linarith]
      ring
    have denom := complementProduct T charge low high
    have hleft : 1-b≤∏p∈T,(1-charge p) := by change (∑p∈T,charge p)≤b at mass;linarith
    have cp : 0≤∏p∈T,cap p := Finset.prod_nonneg (fun p hp=>capNonnegative (hin hp))
    calc
      _ ≤ (∏p∈T,cap p)*(1-b) := mul_le_mul_of_nonneg_right (forestBound P I sub g members child inj twice) (by linarith)
      _ ≤ (∏p∈T,cap p)*(∏p∈T,(1-charge p)) := mul_le_mul_of_nonneg_left hleft cp
      _ = 1 := by rw [←Finset.prod_mul_distrib];exact Finset.prod_eq_one inv

  exact leafBound P I sub g members child inj twice mass small

/-- A finite selection of nonnegative terms is bounded by the geometric series. -/
lemma finiteGeom (S : Finset ℕ) {x : ℚ} (hx : 0 ≤ x) (h1 : x < 1) :
    ∑ i ∈ S, x^i ≤ 1/(1-x) := by
  let N := S.sup id + 1
  have sub : S ⊆ Finset.range N := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  have ble : ∑ i ∈ S, x^i ≤ ∑ i ∈ Finset.range N, x^i :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pow_nonneg hx i)
  have identity (m : ℕ) : (∑ i ∈ Finset.range m, x^i)*(1-x) = 1-x^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,add_mul,ih,pow_succ]; ring
  apply ble.trans
  apply (le_div_iff₀ (by linarith : 0 < 1-x)).mpr
  rw [identity]
  linarith [pow_nonneg hx N]

lemma coreRatioValue : (∏ p ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ).toFinset,
    (1+1/(p:ℚ))) = 68719476736/34360432957 := by
  change (∏ p ∈ ({3,5,7,19,31,223,607,3967,7933,19423} : Finset ℕ), (1+1/(p:ℚ))) = _
  norm_num [Finset.prod_insert]

/-- For leaves whose successor has a prescribed odd part, all exponents above
the first form a subseries of one geometric series. -/
theorem dyadicTail (T : Finset ℕ) {B d : ℕ} (big : ∀ p ∈ T, B < p)
    (shape : ∀ p ∈ T, ∃ i : ℕ, p+1=2^i*d) :
    ∑p∈T,2/((p:ℚ)+1) ≤ 4/((B:ℚ)+1) := by
  classical
  by_cases hne : T.Nonempty
  · let index (p : ℕ) := if hp : p∈T then (shape p hp).choose else 0
    have eq (p : ℕ) (hp : p∈T) : p+1=2^(index p)*d := by
      simpa [index,hp] using (shape p hp).choose_spec
    let A := T.image index
    have an : A.Nonempty := hne.image index
    let k := A.min' an
    obtain ⟨w,hw,iw⟩ := Finset.mem_image.mp (show k ∈ A from Finset.min'_mem A an)
    let j := fun p => index p - k
    have least (p : ℕ) (hp : p∈T) : k ≤ index p :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem index hp)
    have shift (p : ℕ) (hp : p∈T) : p+1=(w+1)*2^(j p) := by
      have h := least p hp
      have split : index p = k + j p := by dsimp [j]; omega
      calc
        p+1 = 2^(index p)*d := eq p hp
        _ = (2^k*d)*2^(j p) := by
          conv_lhs => rw [split,pow_add]
          ac_rfl
        _ = (w+1)*2^(j p) := by rw [eq w hw,iw]
    have inj : Set.InjOn j T := by
      intro p hp q hq e
      have z := shift p hp
      rw [e,←shift q hq] at z
      omega
    have term (p : ℕ) (hp : p∈T) : 2/((p:ℚ)+1)=
        (2/((w:ℚ)+1))*(1/2:ℚ)^(j p) := by
      have e : (p:ℚ)+1=((w:ℚ)+1)*(2:ℚ)^(j p) := by exact_mod_cast shift p hp
      rw [e,div_pow,one_pow]
      field_simp
    have g := finiteGeom (T.image j) (by norm_num : (0:ℚ)≤1/2) (by norm_num : (1/2:ℚ)<1)
    norm_num at g
    have first : (B:ℚ) < w := by exact_mod_cast big w hw
    calc
      _ = (2/((w:ℚ)+1))*∑i∈T.image j,(1/2:ℚ)^i := by
        rw [Finset.sum_image inj,Finset.mul_sum]
        exact Finset.sum_congr rfl term
      _ ≤ (2/((w:ℚ)+1))*2 := mul_le_mul_of_nonneg_left g (by positivity)
      _ = 4/((w:ℚ)+1) := by ring
      _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
    positivity

theorem twoPrimeLeafCharge (T : Finset ℕ) {B z y : ℕ} (zpr : z.Prime) (ypr : y.Prime) (ne : z≠y)
    (big : ∀ p∈T, B<p) (odd : ∀p∈T, p%2=1)
    (smooth : ∀p∈T, ∀r : ℕ, r.Prime → r≠2 → r∣p+1 → r=z ∨ r=y) :
    ∑p∈T,2/((p:ℚ)+1) ≤ 12/((B:ℚ)+1) +
      2*((z:ℚ)/(z-1)*(y:ℚ)/(y-1)-1-1/z-1/y) := by
  classical
  let a (p : ℕ) := (p+1)/2
  let k (p : ℕ) := (a p).factorization 2
  let u (p : ℕ) := a p / 2^(k p)
  have half (p : ℕ) (hp : p∈T) : 2*a p = p+1 := by
    have h := odd p hp
    dsimp [a]; omega
  have posA (p : ℕ) (hp : p∈T) : 0<a p := by have h := half p hp; omega
  have form (p : ℕ) (hp : p∈T) : p+1 = 2 * 2^(k p)*u p := by
    rw [mul_assoc,Nat.ordProj_mul_ordCompl_eq_self (a p) 2,half p hp]
  have unitData (p : ℕ) (hp : p∈T) :
      u p ≠ 0 ∧ ∀r : ℕ, r.Prime → r∣u p → r∈({z,y}:Finset ℕ) := by
    refine ⟨(Nat.ordCompl_pos 2 (posA p hp).ne').ne',?_⟩
    intro r hr hd
    have r2 : r≠2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two (posA p hp).ne' hd
    have dp : r∣p+1 := (form p hp) ▸ (dvd_mul_of_dvd_right hd _)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using smooth p hp r hr r2 dp
  let U := (T.image u).filter (fun v => v≠1 ∧ v≠z ∧ v≠y)
  let D := insert 1 (insert z (insert y U))
  have yU : y ∉ U := fun h => (Finset.mem_filter.mp h).2.2.2 rfl
  have zU : z ∉ insert y U := by
    intro h
    exact (Finset.mem_filter.mp ((Finset.mem_insert.mp h).resolve_left ne)).2.2.1 rfl
  have oneD : 1 ∉ insert z (insert y U) := by
    intro h
    have hu := (Finset.mem_insert.mp ((Finset.mem_insert.mp h).resolve_left zpr.ne_one.symm)).resolve_left ypr.ne_one.symm
    exact (Finset.mem_filter.mp hu).2.1 rfl
  have maps (p : ℕ) (hp : p∈T) : u p ∈ D := by
    by_cases a : u p=1
    · exact Finset.mem_insert.mpr (Or.inl a)
    by_cases b : u p=z
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl b))
    by_cases c : u p=y
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl c)))
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,a,b,c⟩)))
  have allowed (d : ℕ) (hd : d∈D) :
      d ≠ 0 ∧ ∀r : ℕ, r.Prime → r∣d → r∈({z,y}:Finset ℕ) := by
    rcases Finset.mem_insert.mp hd with h|h
    · subst d
      exact ⟨one_ne_zero,fun r hr rd=>(hr.not_dvd_one rd).elim⟩
    rcases Finset.mem_insert.mp h with h|h
    · subst d
      exact ⟨zpr.ne_zero, fun r hr rd => Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr zpr).mp rd))⟩
    rcases Finset.mem_insert.mp h with h|h
    · subst d
      exact ⟨ypr.ne_zero,fun r hr rd=>Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr ypr).mp rd))⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    exact unitData p hp
  have recips := smooth_recip ({z,y}:Finset ℕ) (by
    intro p hp
    rcases Finset.mem_insert.mp hp with h|h
    · exact h ▸ zpr
    · exact (Finset.mem_singleton.mp h) ▸ ypr) D allowed
  change (∑d∈insert 1 (insert z (insert y U)), 1/(d:ℚ)) ≤ _ at recips
  rw [Finset.sum_insert oneD,Finset.sum_insert zU,Finset.sum_insert yU,
    Finset.prod_insert (by simpa using ne),Finset.prod_singleton] at recips
  norm_num only [Nat.cast_one,div_one] at recips
  let fiber (d : ℕ) := T.filter (fun p => u p=d)
  have cutoff (d : ℕ) : ∑ p ∈ fiber d, 2/((p:ℚ)+1) ≤ 4/((B:ℚ)+1) := by
    apply dyadicTail (d:=d) _ (fun p hp => big p (Finset.mem_filter.mp hp).1)
    intro p hp
    obtain ⟨ht,eq⟩ := Finset.mem_filter.mp hp
    exact ⟨k p+1,by rw [pow_succ',←eq]; exact form p ht⟩
  have tail (d : ℕ) (_hd : d∈U) : ∑ p ∈ fiber d, 2/((p:ℚ)+1) ≤ 2*(1/(d:ℚ)) := by
    have inj : Set.InjOn k (fiber d) := by
      intro p hp q hq eq
      have sp := form p (Finset.mem_filter.mp hp).1
      have sq := form q (Finset.mem_filter.mp hq).1
      rw [eq,(Finset.mem_filter.mp hp).2] at sp
      rw [(Finset.mem_filter.mp hq).2] at sq
      omega
    have term (p : ℕ) (hp : p∈fiber d) : 2/((p:ℚ)+1) = 1/(d:ℚ)*(1/2:ℚ)^(k p) := by
      have sp := form p (Finset.mem_filter.mp hp).1
      rw [(Finset.mem_filter.mp hp).2] at sp
      have e : (p:ℚ)+1=2*(2:ℚ)^(k p)*d := by exact_mod_cast sp
      rw [e,div_pow,one_pow]
      field_simp
    have geom := finiteGeom ((fiber d).image k) (by norm_num : (0:ℚ)≤1/2) (by norm_num : (1/2:ℚ)<1)
    norm_num at geom
    calc
      _ = 1/(d:ℚ)*∑i∈(fiber d).image k,(1/2:ℚ)^i := by
        rw [Finset.sum_image inj,Finset.mul_sum]
        exact Finset.sum_congr rfl term
      _ ≤ 1/(d:ℚ)*2 := mul_le_mul_of_nonneg_left geom (by positivity)
      _ = _ := mul_comm _ _
  have tailSum := Finset.sum_le_sum tail
  rw [←Finset.mul_sum] at tailSum
  rw [← Finset.sum_fiberwise_of_maps_to (g:=u) (t:=D) maps]
  change (∑d∈insert 1 (insert z (insert y U)), ∑p∈fiber d,2/((p:ℚ)+1)) ≤ _
  rw [Finset.sum_insert oneD,Finset.sum_insert zU,Finset.sum_insert yU]
  linear_combination 2*recips + tailSum + cutoff 1 + cutoff z + cutoff y

theorem listWeightIdentity (L : List ℕ) (nd : L.Nodup) (pos : ∀ p∈L, 0<p) :
    0 < (L.prod:ℚ) ∧
    (∏ p∈L.toFinset, (1+1/(p:ℚ))) * (L.prod:ℚ) = ((L.map Nat.succ).prod:ℚ) := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨h,nds⟩ := List.nodup_cons.mp nd
    obtain ⟨dpos,formula⟩ := ih nds (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    have pp : (0:ℚ)<p := by exact_mod_cast pos p (List.mem_cons_self ..)
    have pm : p∉ps.toFinset := by simpa only [List.mem_toFinset] using h
    simp only [List.prod_cons,List.map_cons,Nat.cast_mul,Nat.cast_succ,List.toFinset_cons,
      Finset.prod_insert pm]
    refine ⟨mul_pos pp dpos,?_⟩
    calc
      _ = ((1+1/(p:ℚ))*p) * ((∏ q∈ps.toFinset, (1+1/(q:ℚ))) * (ps.prod:ℚ)) := by ring
      _ = _ := by rw [formula]; field_simp

theorem weightsBySubset {X Y : Finset ℕ} (h : X⊆Y) :
    (∏ p∈X, (1+1/(p:ℚ))) ≤ ∏ p∈Y, (1+1/(p:ℚ)) := by
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro p _; positivity
  · intro p _ _; exact le_add_of_nonneg_right (by positivity)

theorem aboveWeightWindow (X : Finset ℕ) (hhi : (∏ p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (yes : List ℕ) (known : ∀p∈yes, p∈X) (nd : yes.Nodup) (pos : ∀p∈yes,0<p)
    (gt : 34360432957*yes.prod < (yes.map Nat.succ).prod*34359738368) : False := by
  obtain ⟨dp,eq⟩ := listWeightIdentity yes nd pos
  have le := (weightsBySubset (show yes.toFinset ⊆ X from fun _ h => known _ (List.mem_toFinset.mp h))).trans hhi
  have lim := mul_le_mul_of_nonneg_right le dp.le
  rw [eq] at lim
  have gt' : (34360432957:ℚ)*(yes.prod:ℚ) < ((yes.map Nat.succ).prod:ℚ)*34359738368 := by exact_mod_cast gt
  linarith

theorem belowWeightWindow (X : Finset ℕ) (L : List ℕ) (sub : X⊆L.toFinset)
    (nd : L.Nodup) (pos : ∀p∈L,0<p) (floorNat : ℕ)
    (hlo : (floorNat:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (no : List ℕ) (absent : ∀p∈no, p∉X)
    (lt : let avail := L.filter fun p => decide (p∉no)
          (avail.map Nat.succ).prod*10000000000000 < floorNat*avail.prod) : False := by
  let A := L.filter fun p => decide (p∉no)
  have cap : X⊆A.toFinset := by
    intro p hp
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨List.mem_toFinset.mp (sub hp),decide_eq_true (fun h=> absent p h hp)⟩
  obtain ⟨dp,eq⟩ := listWeightIdentity A (nd.filter _) (fun p h=>pos p (List.mem_filter.mp h).1)
  have lim := mul_le_mul_of_nonneg_right (hlo.trans (weightsBySubset cap)) dp.le
  rw [eq] at lim
  have lt' : ((A.map Nat.succ).prod:ℚ)*10000000000000 < (floorNat:ℚ)*(A.prod:ℚ) := by exact_mod_cast lt
  linarith

theorem pairPrime223 : Nat.Prime 223 := by norm_num

theorem pairPrime7933 : Nat.Prime 7933 := by norm_num

theorem pairPrime19423 : Nat.Prime 19423 := by norm_num

theorem pairPrime131071 : Nat.Prime 131071 := by norm_num

theorem pairPrime524287 : Nat.Prime 524287 := by norm_num

theorem pairPrime1015423 : Nat.Prime 1015423 := by norm_num
theorem pairPrime8662657 : Nat.Prime 8662657 := by norm_num
theorem pairPrime67108351 : Nat.Prime 67108351 := by norm_num
theorem pairOddCollision {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (hq : q∈n.primeFactors) (op : n.factorization p%2=1)
    (oq : n.factorization q%2=1) (cp : r.Coprime 2) (sq : ¬r^2∣n)
    (dp : r∣p+1) (dq : r∣q+1) : p=q := by
  by_contra ne
  obtain ⟨hpos,eq⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at eq
  have dvd {s : ℕ} (o : n.factorization s%2=1) (d : r∣s+1) : r∣1+s^n.factorization s := by
    rw [add_comm]
    exact d.trans (by simpa only [pow_one] using odd_multiple_factor (b:=s) (d:=1) o)
  have sub : ({p,q}:Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hp hq
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun s : ℕ => 1+s^n.factorization s) sub
  rw [Finset.prod_insert (by simpa using ne),Finset.prod_singleton,eq] at both
  apply sq
  apply (cp.pow_left 2).dvd_of_dvd_mul_left
  simpa only [pow_two] using (Nat.mul_dvd_mul (dvd op dp) (dvd oq dq)).trans both

theorem unitComponentBalance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏p∈n.primeFactors,(1+1/(p:ℚ)^n.factorization p))=2 := by
  have hpos := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1
  have nz : (n:ℚ)≠0 := by exact_mod_cast hpos.ne'
  have num : (∏p∈n.primeFactors,(1+(p:ℚ)^n.factorization p))=2*n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have den : (∏p∈n.primeFactors,(p:ℚ)^n.factorization p)=n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self hpos.ne'
  calc
    _ = ∏p∈n.primeFactors,(1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have pn : (p:ℚ)≠0 := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
      field_simp
      ring
    _ = _ := by rw [Finset.prod_div_distrib,num,den]; field_simp

set_option maxHeartbeats 3000000 in
theorem pairWindow64000000000 (p : ℕ) (hp : p.Prime) (lo : 40422<p) (cap : p≤64000000000)
    (residue : p%3=1)
    (available : ∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ 65537 :: ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]: List ℕ))
    (sq : ∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) : p∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]: List ℕ) := by
  let slots : List ℕ := [223,7933,19423]
  let cands : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  let bases := slots ++ cands
  let testDivisors : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,89,97,103,107,109,113,127,131,157,167,181,229,233,281,293,373,383,401,439,761,839,991,1697,1879,2017,2089,2693,3079,3623,3911,4789,6917,8941,9241,19379,20479,21647,24733,27823,28201,30241,33773,69383,90841,115831]

  let subsetProducts (limit : ℕ) (L : List ℕ) : List ℕ :=
    L.foldr (fun q rest => rest ++ ((rest.map (q * ·)).filter (· ≤ limit))) [1]
  have subNil (limit : ℕ) : subsetProducts limit [] = [1] := rfl
  have subCons (limit q : ℕ) (qs : List ℕ) : subsetProducts limit (q::qs) =
      subsetProducts limit qs ++ (((subsetProducts limit qs).map (q * ·)).filter (· ≤ limit)) := rfl

  have product_mem {L : List ℕ} {T : Finset ℕ} {limit : ℕ}
      (allowed : ∀ x ∈ T, x ∈ L) (pos : ∀ x ∈ T, 0 < x) (cap : ∏ x ∈ T, x ≤ limit) :
      (∏ x ∈ T, x) ∈ subsetProducts limit L := by
    induction L generalizing T with
    | nil =>
      have ht : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => List.not_mem_nil (allowed x hx))
      simp [ht,subNil]
    | cons q qs ih =>
      rw [subCons, List.mem_append]
      by_cases hq : q ∈ T
      · right
        have allow : ∀ x ∈ T.erase q, x ∈ qs := by
          intro x hx
          exact (List.mem_cons.mp (allowed x (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
        have eq := Finset.mul_prod_erase T (fun x : ℕ => x) hq
        have le : (∏ x ∈ T.erase q, x) ≤ ∏ x ∈ T, x := by
          rw [← eq]
          exact Nat.le_mul_of_pos_left _ (pos q hq)
        refine List.mem_filter.mpr ⟨?_, by simpa using cap⟩
        exact List.mem_map.mpr ⟨_, ih allow (fun x hx => pos x (Finset.mem_erase.mp hx).2) (le.trans cap),eq⟩
      · left
        exact ih (fun x hx => (List.mem_cons.mp (allowed x hx)).resolve_left (fun e => hq (e ▸ hx))) pos cap

  let oddProducts : List ℕ := [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873,19423,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,154082659,223,26072616103,26072317729,14965162273,7482579241,3863544799,3741311809,1931772511,1811514409,935322433,233831779,226439329,116916001,58458781,34650409,29228833,14152249,4331329,1769059]
  have productTable : subsetProducts 32000000000 bases = oddProducts := by
    have h0 : subsetProducts 32000000000 [] = [1] := rfl
    have h1 : subsetProducts 32000000000 [61816720351] = [1] := by
      rw [subCons,h0]
      decide
    have h2 : subsetProducts 32000000000 [59860992511,61816720351] = [1] := by
      rw [subCons,h1]
      decide
    have h3 : subsetProducts 32000000000 [39444906847,59860992511,61816720351] = [1] := by
      rw [subCons,h2]
      decide
    have h4 : subsetProducts 32000000000 [34360786951,39444906847,59860992511,61816720351] = [1] := by
      rw [subCons,h3]
      decide
    have h5 : subsetProducts 32000000000 [34360131583,34360786951,39444906847,59860992511,61816720351] = [1] := by
      rw [subCons,h4]
      decide
    have h6 : subsetProducts 32000000000 [33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1] := by
      rw [subCons,h5]
      decide
    have h7 : subsetProducts 32000000000 [28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951] := by
      rw [subCons,h6]
      decide
    have h8 : subsetProducts 32000000000 [17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327] := by
      rw [subCons,h7]
      decide
    have h9 : subsetProducts 32000000000 [16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663] := by
      rw [subCons,h8]
      decide
    have h10 : subsetProducts 32000000000 [16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317] := by
      rw [subCons,h9]
      decide
    have h11 : subsetProducts 32000000000 [15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087] := by
      rw [subCons,h10]
      decide
    have h12 : subsetProducts 32000000000 [7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967] := by
      rw [subCons,h11]
      decide
    have h13 : subsetProducts 32000000000 [7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927] := by
      rw [subCons,h12]
      decide
    have h14 : subsetProducts 32000000000 [5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143] := by
      rw [subCons,h13]
      decide
    have h15 : subsetProducts 32000000000 [4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087] := by
      rw [subCons,h14]
      decide
    have h16 : subsetProducts 32000000000 [4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831] := by
      rw [subCons,h15]
      decide
    have h17 : subsetProducts 32000000000 [3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951] := by
      rw [subCons,h16]
      decide
    have h18 : subsetProducts 32000000000 [2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647] := by
      rw [subCons,h17]
      decide
    have h19 : subsetProducts 32000000000 [2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503] := by
      rw [subCons,h18]
      decide
    have h20 : subsetProducts 32000000000 [2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083] := by
      rw [subCons,h19]
      decide
    have h21 : subsetProducts 32000000000 [1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087] := by
      rw [subCons,h20]
      decide
    have h22 : subsetProducts 32000000000 [1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207] := by
      rw [subCons,h21]
      decide
    have h23 : subsetProducts 32000000000 [1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343] := by
      rw [subCons,h22]
      decide
    have h24 : subsetProducts 32000000000 [636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863] := by
      rw [subCons,h23]
      decide
    have h25 : subsetProducts 32000000000 [554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111] := by
      rw [subCons,h24]
      decide
    have h26 : subsetProducts 32000000000 [536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807] := by
      rw [subCons,h25]
      decide
    have h27 : subsetProducts 32000000000 [277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023] := by
      rw [subCons,h26]
      decide
    have h28 : subsetProducts 32000000000 [116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561] := by
      rw [subCons,h27]
      decide
    have h29 : subsetProducts 32000000000 [116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223] := by
      rw [subCons,h28]
      decide
    have h30 : subsetProducts 32000000000 [67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351] := by
      rw [subCons,h29]
      decide
    have h31 : subsetProducts 32000000000 [33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167] := by
      rw [subCons,h30]
      decide
    have h32 : subsetProducts 32000000000 [17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313] := by
      rw [subCons,h31]
      decide
    have h33 : subsetProducts 32000000000 [16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183] := by
      rw [subCons,h32]
      decide
    have h34 : subsetProducts 32000000000 [8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657] := by
      rw [subCons,h33]
      decide
    have h35 : subsetProducts 32000000000 [8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383] := by
      rw [subCons,h34]
      decide
    have h36 : subsetProducts 32000000000 [4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271] := by
      rw [subCons,h35]
      decide
    have h37 : subsetProducts 32000000000 [1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573] := by
      rw [subCons,h36]
      decide
    have h38 : subsetProducts 32000000000 [1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423] := by
      rw [subCons,h37]
      decide
    have h39 : subsetProducts 32000000000 [524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287] := by
      rw [subCons,h38]
      decide
    have h40 : subsetProducts 32000000000 [262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147] := by
      rw [subCons,h39]
      decide
    have h41 : subsetProducts 32000000000 [155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383] := by
      rw [subCons,h40]
      decide
    have h42 : subsetProducts 32000000000 [131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193] := by
      rw [subCons,h41]
      decide
    have h43 : subsetProducts 32000000000 [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873] := by
      rw [subCons,h42]
      decide
    have h44 : subsetProducts 32000000000 [19423,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873,19423,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849] := by
      rw [subCons,h43]
      decide
    have h45 : subsetProducts 32000000000 [7933,19423,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873,19423,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,154082659] := by
      rw [subCons,h44]
      decide
    have h46 : subsetProducts 32000000000 [223,7933,19423,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351] = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873,19423,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,154082659,223,26072616103,26072317729,14965162273,7482579241,3863544799,3741311809,1931772511,1811514409,935322433,233831779,226439329,116916001,58458781,34650409,29228833,14152249,4331329,1769059] := by
      rw [subCons,h45]
      decide
    exact h46

  let coveredRow (u : ℕ) : Prop := ∀ k ∈ List.range 36, ∀ j ∈ List.range 3,
      let p := 2^k*65537^j*u-1
      0 < k → 40422 < p → p ≤ 64000000000 → p%3=1 →
      p ∈ cands ∨ ∃ d ∈ testDivisors, 1<d ∧ d<p ∧ d∣p
  let checkEntry (u k j : ℕ) : Bool :=
    let p := 2^k*65537^j*u-1
    if k=0 ∨ p≤40422 ∨ 64000000000<p ∨ p%3≠1 then true
    else if p∈cands then true
    else testDivisors.any fun d => decide (1<d ∧ d<p ∧ p%d=0)
  let checkRow (u : ℕ) : Bool :=
    (List.range 36).all fun k => (List.range 3).all fun j => checkEntry u k j
  have rowSound {u : ℕ} (ok : checkRow u = true) : coveredRow u := by
    intro k hk j hj
    dsimp only
    intro kp l h r
    have val : checkEntry u k j = true := List.all_eq_true.mp (List.all_eq_true.mp ok k hk) j hj
    unfold checkEntry at val
    dsimp only at val
    rw [if_neg (by omega)] at val
    by_cases mem : 2^k*65537^j*u-1 ∈ cands
    · exact Or.inl mem
    · rw [if_neg mem] at val
      obtain ⟨d,hd,w⟩ := List.any_eq_true.mp val
      have w' := of_decide_eq_true w
      exact Or.inr ⟨d,hd,w'.1,w'.2.1,Nat.dvd_of_mod_eq_zero w'.2.2⟩
  have coverTable : ∀u∈oddProducts,coveredRow u := by
    intro u hu
    apply rowSound
    simp only [oddProducts,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide

  let a := (p+1)/2
  let k := a.factorization 2
  let m := a / 2^k
  let j := m.factorization 65537
  let t := m / 65537^j
  have odd := hp.eq_two_or_odd.resolve_left (show p≠2 by omega)
  have ha : 2*a=p+1 := by dsimp [a]; omega
  have ha0 : 0<a := by omega
  have em : 2^k*m=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have dm : m∣a := Nat.ordCompl_dvd a 2
  have hm : m≠0 := (Nat.ordCompl_pos 2 ha0.ne').ne'
  have m2 : ¬2∣m := Nat.not_dvd_ordCompl Nat.prime_two ha0.ne'
  have et : 65537^j*t=m := Nat.ordProj_mul_ordCompl_eq_self m 65537
  have dt : t∣m := Nat.ordCompl_dvd m 65537
  have tz : ¬65537∣t := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 65537) hm
  have da : a∣p+1 := ha ▸ dvd_mul_left a 2
  have dshift := dt.trans (dm.trans da)
  have t2 : ¬2∣t := fun h => m2 (h.trans dt)
  have ss : Squarefree t := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hd
    have dr := (dvd_mul_right r r).trans hd
    have r2 : r≠2 := by rintro rfl; exact t2 dr
    have rz : r≠65537 := by rintro rfl; exact tz dr
    exact sq r hr r2 rz (by simpa only [pow_two] using hd.trans dshift)
  have allow (r : ℕ) (hr : r∈t.primeFactors) : r∈bases := by
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hr
    have r2 : r≠2 := by rintro rfl; exact t2 div
    have rz : r≠65537 := by rintro rfl; exact tz div
    rcases List.mem_append.mp (available r pr r2 (div.trans dshift)) with h|h
    · exact List.mem_append_left cands h
    · exact List.mem_append_right slots ((List.mem_cons.mp h).resolve_left rz)
  have eq := Nat.prod_primeFactors_of_squarefree ss
  have bound : ∏r∈t.primeFactors,r ≤ 32000000000 := by
    rw [eq]
    have le := Nat.le_of_dvd ha0 (dt.trans dm)
    clear * - le ha cap
    omega
  have mem := product_mem (L:=bases) allow (fun r hr=>(Nat.mem_primeFactors.mp hr).1.pos) bound
  rw [productTable,eq] at mem
  have hk : k+1<36 := by
    by_contra! h
    have hlarge : (2:ℕ)^35≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have le := Nat.le_of_dvd ha0 (show 2^k∣a from ⟨m,em.symm⟩)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have hj : j<3 := by
    by_contra! h
    have hlarge : (65537:ℕ)^3≤65537^j := Nat.pow_le_pow_right (by decide) h
    have le := Nat.le_of_dvd ha0 ((show 65537^j∣m from ⟨t,et.symm⟩).trans dm)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have form : 2^(k+1)*65537^j*t-1=p := by rw [mul_assoc,et,pow_succ',mul_assoc,em,ha]; omega
  have row := coverTable t mem (k+1) (List.mem_range.mpr hk) j (List.mem_range.mpr hj)
  dsimp only at row
  rw [form] at row
  rcases row (by omega) lo cap residue with hc|⟨d,_,hd1,hdp,hd⟩
  · exact hc
  · rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

theorem ordinaryEuler (A : Finset ℕ) (big : ∀r∈A,7933≤r) (card : A.card≤55) :
    (∏r∈insert 2 (insert 223 A),(r:ℚ)/(r-1))≤51/25 := by
  have rpos (r : ℕ) (hr : r∈A) : (7933:ℚ)≤r := by exact_mod_cast big r hr
  have terms (r : ℕ) (hr : r∈A) : 1/((r:ℚ)-1)≤1/7932 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [rpos r hr])
  have sm : (∑r∈A,1/((r:ℚ)-1))≤55/7932 := calc
    _ ≤ ∑_r∈A,(1:ℚ)/7932 := Finset.sum_le_sum terms
    _ = (A.card:ℚ)*(1/7932) := by simp
    _ ≤ _ := by have c : (A.card:ℚ)≤55 := by exact_mod_cast card
                linarith
  have product := prod_one_add_le_inv_one_sub A (fun r => 1/((r:ℚ)-1))
    (fun r hr => one_div_nonneg.mpr (by linarith [rpos r hr])) (by linarith)
  have up : (∏r∈A,(r:ℚ)/(r-1)) ≤ 1/(1-55/7932) := calc
    _ = ∏r∈A,(1+1/((r:ℚ)-1)) := by
      apply Finset.prod_congr rfl
      intro r hr
      field_simp [show (r:ℚ)-1≠0 by linarith [rpos r hr]]
      ring
    _ ≤ _ := product.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have n223 : 223∉A := fun h => (by have := big 223 h; omega)
  have n2 : 2∉insert 223 A := by
    intro h; have := big 2 ((Finset.mem_insert.mp h).resolve_left (by decide)); omega
  rw [Finset.prod_insert n2,Finset.prod_insert n223]
  norm_num at up ⊢
  linarith

set_option maxHeartbeats 1800000 in
theorem canonicalGap (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000201301987:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]:List ℕ) → r.Prime → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r≠65537 → r∈([223,7933,19423]++[63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]:List ℕ) → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000201301987 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071, m155383, m262147, m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071, m155383, m262147, m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) h m116916223 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                        have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) pairPrime8662657 (by decide))
                        have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) pairPrime67108351 (by decide))
                        have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=116916223) h m116916223 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                        have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351, m116917561, m277205023, m536866807, m554410111, m636452863]) (by decide)
                      · by_cases m116917561 : 116917561∈X
                        · have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) pairPrime8662657 (by decide))
                          have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) pairPrime67108351 (by decide))
                          have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=116917561) h m116917561 (by decide) pairPrime223 (by decide) (by decide) (by decide) (by decide) (by decide)
                          have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) h m155383 (by decide) pairPrime19423 (by decide) (by decide) (by decide) (by decide) (by decide)
                          exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351, m116916223, m277205023, m536866807, m554410111, m636452863]) (by decide)
                        · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,116917561] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351, m116916223, m116917561]) (by decide)
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) h m4194271 (by decide) pairPrime131071 (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m33554167, m67108351]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) pairPrime8662657 (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m16777183, m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) pairPrime524287 (by decide))
              exact low [63463,524287,1048573] (by simp [m63463, m524287, m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463, m524287, m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463, m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463, m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463, m131071]) (by decide)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (smooth_recip)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18 (prod_one_add_le_inv_one_sub)

theorem residueLeafCharge (T A : Finset ℕ) {y : ℕ} (yp : y.Prime) (y2 : y≠2)
    (apr : ∀r∈A,r.Prime) (big : ∀r∈A,7933≤r) (card : A.card≤55)
    (res : ∀p∈T,p%3=1) (odd : ∀p∈T,p%2=1) (hit : ∀p∈T,y∣p+1)
    (allowed : ∀p∈T,∀r : ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A)) :
    (∑p∈T,2/((p:ℚ)+1)) ≤ (34/25)*(1/(y:ℚ)) ∧
    (y%3=2 → (∑p∈T,2/((p:ℚ)+1)) ≤ (52/75)*(1/(y:ℚ))) := by
  classical
  let u (p : ℕ) := (p+1)/(2*y)
  have eq (p : ℕ) (hp : p∈T) : (2*y)*u p=p+1 := by
    apply Nat.mul_div_cancel'
    have cp := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun d => y2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two yp).mp d).symm)
    exact cp.mul_dvd_of_dvd_of_dvd (by have := odd p hp; omega) (hit p hp)
  have inj : Set.InjOn u T := by
    intro p hp q hq e
    have h := congrArg (fun t => (2*y)*t) e
    simpa only [eq p hp,eq q hq,Nat.add_right_cancel_iff] using h
  have pr {r : ℕ} (hr : r∈insert 2 (insert 223 A)) : r.Prime := by
    rcases Finset.mem_insert.mp hr with rfl|h
    · exact Nat.prime_two
    rcases Finset.mem_insert.mp h with rfl|h
    · norm_num
    exact apr r h
  have smooth (v : ℕ) (hv : v∈T.image u) : v≠0 ∧
      ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    have e := eq p hp
    refine ⟨?_,fun r rp d => allowed p hp r rp (e ▸ dvd_mul_of_dvd_right d _)⟩
    intro h
    rw [h,mul_zero] at e
    omega
  let U := T.image u
  let V := U.image (2*·)
  have disj : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro t hu hv
    obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp hu
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hv
    obtain ⟨q,hq,eq'⟩ := Finset.mem_image.mp hw
    have h : p+1=2*(q+1) := by
      rw [←eq p hp,←eq q hq,ep,←e,←eq']
      ring
    have rp := res p hp
    have rq := res q hq
    omega
  have uv (v : ℕ) (h : v∈U∪V) : v≠0 ∧ ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
    rcases Finset.mem_union.mp h with h|h
    · exact smooth v h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    have sw := smooth w hw
    refine ⟨Nat.mul_ne_zero (by decide) sw.1,?_⟩
    intro r hp d
    rcases hp.dvd_mul.mp d with d|d
    · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d))
    · exact sw.2 r hp d
  have total : (∑w∈U∪V,1/(w:ℚ)) = (3/2)*(∑w∈U,1/(w:ℚ)) := by
    have vinj : Set.InjOn (fun w : ℕ => 2*w) U := by
      intro a ha b hb e
      change 2*a=2*b at e
      omega
    have vs : (∑w∈V,1/(w:ℚ)) = (1/2)*(∑w∈U,1/(w:ℚ)) := by
      dsimp only [V]
      rw [Finset.sum_image vinj,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      push_cast
      ring
    rw [Finset.sum_union disj,vs]
    ring
  have bound := (smooth_recip (insert 2 (insert 223 A)) (fun _ h=>pr h) (U∪V) uv).trans (ordinaryEuler A big card)
  rw [total] at bound
  have bound2 (hy : y%3=2) : (∑w∈U,1/(w:ℚ))≤52/75 := by
    have omitted : 1∉U∪V := by
      intro h
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
        have f := eq p hp
        rw [e,mul_one] at f
        have rp := res p hp
        omega
      · obtain ⟨w,_,h⟩ := Finset.mem_image.mp h
        omega
    have extra (x : ℕ) (h : x∈insert 1 (U∪V)) :
        x≠0 ∧ ∀r : ℕ,r.Prime → r∣x → r∈insert 2 (insert 223 A) := by
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨one_ne_zero,fun r hr d => (hr.not_dvd_one d).elim⟩
      exact uv x h
    have e := (smooth_recip (insert 2 (insert 223 A)) (fun _ h => pr h) _ extra).trans (ordinaryEuler A big card)
    rw [Finset.sum_insert omitted,total] at e
    norm_num only [Nat.cast_one,div_one] at e
    linarith
  have term (p : ℕ) (hp : p∈T) : 2/((p:ℚ)+1)=1/(y:ℚ)*(1/(u p:ℚ)) := by
    have eql : 2*(y:ℚ)*(u p:ℚ)=(p:ℚ)+1 := by exact_mod_cast eq p hp
    rw [←eql]; ring
  have equal : (∑p∈T,2/((p:ℚ)+1))=(∑w∈U,1/(w:ℚ))*(1/(y:ℚ)) := by
    rw [mul_comm]
    change _=(1/(y:ℚ))*(∑v∈T.image u,1/(v:ℚ))
    rw [Finset.sum_image inj,Finset.mul_sum]
    exact Finset.sum_congr rfl term
  rw [equal]
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith only [bound]) (by positivity)
  · exact fun h => mul_le_mul_of_nonneg_right (bound2 h) (by positivity)

theorem residueForestTail (P F A : Finset ℕ) {B y count : ℕ} (yp : y.Prime) (_yz : y≠65537)
    (data : ∀p∈P, p.Prime ∧ p≠2) (fcard : F.card ≤ count)
    (cover : ∀p∈P, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r=65537 ∨ r=y ∨ r∈P∪F)
    (unique : ∀p∈P, ∀q∈P, ∀r∈P∪F, r∣p+1 → r∣q+1 → p=q)
    (y2 : y≠2) (apr : ∀r∈A,r.Prime) (abig : ∀r∈A,7933≤r) (acard : A.card≤55)
    (leafLarge : ∀p∈P,(∀r∈P, ¬r∣p+1) → ¬y∣p+1 → B<p)
    (leafAllowed : ∀p∈P,(∀r∈P, ¬r∣p+1) → ∀r : ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A))
    (res : ∀p∈P,p%3=1) {c : ℚ} (cs : 34/25≤c ∨ (y%3=2 ∧ 52/75≤c))
    {b : ℚ} (budget : 2*(count:ℚ)/(B+1) + 12/((B:ℚ)+1) +
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573) + c*(1/(y:ℚ)) ≤ b) (small : b<1) :
    (∏p∈P, (1+1/(p:ℚ)))*(1-b)≤1 := by
  classical
  let child (A : Finset ℕ) (p : ℕ) : Prop := ∃r∈A, r∣p+1
  let pick (A : Finset ℕ) (p : ℕ) := if h : child A p then h.choose else 0
  have spec {A : Finset ℕ} {p : ℕ} (h : child A p) : pick A p∈A ∧ pick A p∣p+1 := by
    dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec
  have inject {A T : Finset ℕ} (hA : A⊆P∪F) (hT : T⊆P) (hc : ∀p∈T,child A p) :
      Set.InjOn (pick A) T := by
    intro p hp q hq he
    have cp := spec (hc p hp)
    have cq := spec (hc q hq)
    exact unique p (hT hp) q (hT hq) _ (hA cp.1) cp.2 (he ▸ cq.2)
  let I := P.filter (child P)
  let L := P \ I
  let D := L.filter (fun p => y∣p+1)
  let U := L \ D
  let K := U.filter (child F)
  let H := U \ K
  have sI : I⊆P := Finset.filter_subset _ _
  have sL : L⊆P := Finset.sdiff_subset
  have sD : D⊆L := Finset.filter_subset _ _
  have sU : U⊆L := Finset.sdiff_subset
  have sK : K⊆U := Finset.filter_subset _ _
  have sH : H⊆U := Finset.sdiff_subset
  have noChild {p : ℕ} (hp : p∈L) : ∀r∈P, ¬r∣p+1 := by
    intro r hr dv
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp hp
    exact nI (Finset.mem_filter.mpr ⟨hpP,r,hr,dv⟩)
  have high {p : ℕ} (hp : p∈U) : B<p := by
    obtain ⟨hpL,nD⟩ := Finset.mem_sdiff.mp hp
    exact leafLarge p (sL hpL) (noChild hpL) (fun dv => nD (Finset.mem_filter.mpr ⟨hpL,dv⟩))
  have ic (p : ℕ) (hp : p∈I) : child P p := (Finset.mem_filter.mp hp).2
  have kc (p : ℕ) (hp : p∈K) : child F p := (Finset.mem_filter.mp hp).2
  have kcard := (Finset.card_le_card_of_injOn (pick F) (fun p hp => (spec (kc p hp)).1)
    (inject Finset.subset_union_right (sK.trans (sU.trans sL)) kc)).trans fcard
  have kcharge : (∑p∈K,2/((p:ℚ)+1)) ≤ 2*(count:ℚ)/(B+1) := by
    have per (p : ℕ) (hp : p∈K) : (2:ℚ)/(p+1) ≤ 2/(B+1) := by
      have h : (B:ℚ) < p := by exact_mod_cast high (sK hp)
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    calc
      _ ≤ ∑ _p∈K, (2:ℚ)/(B+1) := Finset.sum_le_sum per
      _ = (K.card:ℚ)*(2/(B+1)) := by simp
      _ ≤ (count:ℚ)*(2/(B+1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast kcard) (by positivity)
      _ = _ := by ring
  have far {p : ℕ} (hp : p∈H) : p∈P := sL (sU (sH hp))
  have pure (p : ℕ) (hp : p∈H) (r : ℕ) (hr : r.Prime) (r2 : r≠2) (d : r∣p+1) :
      r=65537 ∨ r=1048573 := by
    obtain ⟨hpU,nK⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp (sU hpU)
    rcases cover p hpP r hr r2 d with h|h|h
    · exact Or.inl h
    · subst r
      obtain ⟨hpL,nD⟩ := Finset.mem_sdiff.mp hpU
      exact (nD (Finset.mem_filter.mpr ⟨hpL,d⟩)).elim
    rcases Finset.mem_union.mp h with h|h
    · exact (nI (Finset.mem_filter.mpr ⟨hpP,r,h,d⟩)).elim
    · exact (nK (Finset.mem_filter.mpr ⟨hpU,r,h,d⟩)).elim
  have charge := twoPrimeLeafCharge H (B:=B) (by norm_num : Nat.Prime 65537)
    (by norm_num : Nat.Prime 1048573) (by decide)
    (fun p hp => high (sH hp))
    (fun p hp => (data p (far hp)).1.eq_two_or_odd.resolve_left (data p (far hp)).2) pure
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.reduceSub,
    show (65537:ℚ)-1=65536 by norm_num,show (1048573:ℚ)-1=1048572 by norm_num] at charge
  have hitParts := residueLeafCharge D A yp y2 apr abig acard
    (fun p hp => res p (sL (sD hp)))
    (fun p hp => (data p (sL (sD hp))).1.eq_two_or_odd.resolve_left (data p (sL (sD hp))).2)
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun p hp => leafAllowed p (sL (sD hp)) (noChild (sD hp)))
  have hitCharge : (∑p∈D,2/((p:ℚ)+1))≤c*(1/(y:ℚ)) := by
    rcases cs with h|⟨mod,le⟩
    · exact hitParts.1.trans (mul_le_mul_of_nonneg_right h (by positivity))
    · exact (hitParts.2 mod).trans (mul_le_mul_of_nonneg_right le (by positivity))
  have total : (∑p∈L,2/((p:ℚ)+1)) ≤ b := by
    have split : (∑p∈H,2/((p:ℚ)+1)) + (∑p∈K,2/((p:ℚ)+1)) = ∑p∈U,2/((p:ℚ)+1) := Finset.sum_sdiff sK
    have rest : (∑p∈U,2/((p:ℚ)+1)) + (∑p∈D,2/((p:ℚ)+1)) = ∑p∈L,2/((p:ℚ)+1) := Finset.sum_sdiff sD
    rw [←rest,←split]
    linarith only [charge,kcharge,hitCharge,budget]
  have forest := forestLeafBound P I sI (pick P) (fun p hp => (data p hp).1.two_le)
    (fun p hp => (spec (ic p hp)).1) (inject Finset.subset_union_left sI ic)
    (fun p hp =>
      let ch := spec (ic p hp)
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (data _ ch.1).1 (data _ ch.1).2
        (data p (sI hp)).1 (data p (sI hp)).2 ch.2) total small
  have weq : (∏p∈P,(1+1/(p:ℚ))) = ∏p∈P,((p:ℚ)+1)/p := by
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (data p hp).1.ne_zero
    field_simp
  rwa [weq]

set_option maxHeartbeats 800000 in
theorem singletonWindowConstraints {n y B floorNat : ℕ} (opts : List ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 48≤n.factorization 2)
    (absent : ¬65537∣n) (yp : y.Prime) (hy : 2≤n.factorization y)
    (yl : 40422<y) (yz : y≠65537)
    (simple : ∀r : ℕ, r.Prime → r≠2 → r≠65537 → r≠y → ¬r^2∣n)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (opt : ∀p∈opts, 19423<p ∧ p≤B ∧ p≠65537 ∧ p≠y)
    (length : opts.length≤51)
    (gap : ∀p : ℕ, p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 →
      p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (window : ∀p : ℕ, p.Prime → 40422<p → p≤B → p%3=1 →
      (∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ 65537 :: opts) →
      (∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) → p∈opts)
    {c : ℚ} (cs : 34/25≤c ∨ (y%3=2 ∧ 52/75≤c))
    {b : ℚ} (budget : 2*((10+opts.length:ℕ):ℚ)/(B+1)+12/((B:ℚ)+1)+
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573)+c*(1/(y:ℚ))≤b) (small : b<1)
    (floorCheck : (floorNat:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-b)) :
    ∃X : Finset ℕ, X⊆opts.toFinset ∧
      (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368 ∧
      (floorNat:ℚ)/10000000000000 ≤ (∏p∈X,(1+1/(p:ℚ))) ∧
      (∀ {p r : ℕ}, p∈X → r∈opts → r.Prime → r∣p+1 → r∈X) ∧
      (∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
        r≠2 → r≠65537 → r≠y → r∣p+1 → r∣q+1 → False) := by
  classical
  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let C := core.toFinset
  let X := opts.toFinset.filter (·∈n.primeFactors)
  let F := C∪X
  let P := n.primeFactors.filter (fun p => p≠2 ∧ p≠65537 ∧ p≠y ∧ p∉F)
  let R (A : Finset ℕ) := ∏p∈A,(1+1/(p:ℚ))
  let f (p : ℕ) := 1+1/(p:ℚ)^n.factorization p
  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have sval {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) :
      n.factorization p=1 := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have a := pr.factorization_pos_of_dvd hn0 d
    have a' := mt (pr.pow_dvd_iff_le_factorization hn0).mpr (simple p pr p2 pz py)
    omega
  have cdata {p : ℕ} (hp : p∈C) : p∈n.primeFactors ∧ 2<p ∧ p≤19423 := by
    have h : p∈core := List.mem_toFinset.mp hp
    have hpr : ∀q∈core, q.Prime ∧ 2<q ∧ q≤19423 := by
      intro q hq
      simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact ⟨Nat.mem_primeFactors.mpr ⟨(hpr p h).1,known p h,hn0⟩,(hpr p h).2⟩
  have xdata {p : ℕ} (hp : p∈X) : p∈n.primeFactors ∧ 19423<p ∧ p≤B ∧ p≠65537 ∧ p≠y :=
    ⟨(Finset.mem_filter.mp hp).2,opt p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)⟩
  have pdata {p : ℕ} (hp : p∈P) : p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y ∧ p∉F := Finset.mem_filter.mp hp
  have ordinary {p : ℕ} (hp : p∈P∪F) : p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y := by
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨mem,n2,nz,ny,_⟩ := pdata h
      exact ⟨mem,n2,nz,ny⟩
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨mem,lo,hi⟩ := cdata h
      exact ⟨mem,by omega,by omega,by omega⟩
    obtain ⟨mem,lo,_,hz,hy⟩ := xdata h
    exact ⟨mem,by omega,hz,hy⟩
  have expo {p : ℕ} (hp : p∈P∪F) : n.factorization p=1 :=
    let h:=ordinary hp; sval h.1 h.2.1 h.2.2.1 h.2.2.2
  have cMem {p : ℕ} (hp : p∈C) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_left _ hp)
  have xMem {p : ℕ} (hp : p∈X) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_right _ hp)
  have pMem {p : ℕ} (hp : p∈P) : p∈P∪F := Finset.mem_union_left _ hp
  have cp {r : ℕ} (hp : r.Prime) (h2 : r≠2) : r.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).symm
  have succDiv {p r : ℕ} (mem : p∈n.primeFactors) (o : n.factorization p%2=1)
      (hr : r.Prime) (r2 : r≠2) (dv : r∣p+1) : r∈n.primeFactors := by
    have v := Nat.mem_primeFactors.mp mem
    exact Nat.mem_primeFactors.mpr ⟨hr,component_divisor hn v.1 v.2.1 (cp hr r2)
      (dv.trans (by simpa only [pow_one] using odd_multiple_factor (b:=p) (d:=1) o)),hn0⟩
  have cover {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) : p∈P∪F := by
    by_cases knownF : p∈F
    · exact Finset.mem_union_right _ knownF
    exact pMem (Finset.mem_filter.mpr ⟨hp,p2,pz,py,knownF⟩)
  have fcard : F.card ≤ 10+opts.length := by
    have ccard : C.card=10 := by decide
    have xc := (Finset.card_le_card (Finset.filter_subset (·∈n.primeFactors) opts.toFinset)).trans opts.toFinset_card_le
    exact (Finset.card_union_le C X).trans (by rw [ccard]; exact Nat.add_le_add_left xc _)
  let slots : List ℕ := [223,7933,19423]
  have spent : ∀r∈core,r∉slots → ∃t∈core,r∣t+1 := by
    intro r hr free
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨5,by decide,by decide⟩
    · exact ⟨19,by decide,by decide⟩
    · exact ⟨223,by decide,by decide⟩
    · exact ⟨607,by decide,by decide⟩
    · exact ⟨3967,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact ⟨19423,by decide,by decide⟩
    · exact ⟨7933,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact (free (by decide)).elim
  have openSlot {p r : ℕ} (hp : p∈P) (hr : r∈C) (d : r∣p+1) : r∈slots := by
    by_contra bad
    obtain ⟨t,ht,dr⟩ := spent r (List.mem_toFinset.mp hr) bad
    have htC : t∈C := List.mem_toFinset.mpr ht
    obtain ⟨rm,r2,rz,ry⟩ := ordinary (cMem hr)
    have pr := (Nat.mem_primeFactors.mp rm).1
    have eq := pairOddCollision hn (pdata hp).1 (cdata htC).1 (by simp [expo (pMem hp)])
      (by simp [expo (cMem htC)]) (cp pr r2) (simple r pr r2 rz ry) d dr
    exact (pdata hp).2.2.2.2 (eq ▸ Finset.mem_union_left _ htC)
  have divCover (p : ℕ) (hp : p∈P) (r : ℕ) (pr : r.Prime) (r2 : r≠2) (dv : r∣p+1) :
      r=65537 ∨ r=y ∨ r∈P∪F := by
    by_cases z : r=65537
    · exact Or.inl z
    by_cases e : r=y
    · exact Or.inr (Or.inl e)
    exact Or.inr (Or.inr (cover (succDiv (pdata hp).1 (by simp [expo (pMem hp)]) pr r2 dv) r2 z e))
  have leafOpts {p : ℕ} (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1)
      {r : ℕ} (pr : r.Prime) (r2 : r≠2) (dv : r∣p+1) : r=65537 ∨ r=y ∨ r∈slots++opts := by
    rcases divCover p hp r pr r2 dv with z|e|h
    · exact Or.inl z
    · exact Or.inr (Or.inl e)
    rcases Finset.mem_union.mp h with h|h
    · exact (leaf r h dv).elim
    rcases Finset.mem_union.mp h with h|h
    · exact Or.inr (Or.inr (List.mem_append_left opts (openSlot hp h dv)))
    · exact Or.inr (Or.inr (List.mem_append_right slots (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)))
  let names : List ℕ := [7933,19423,65537,y]++opts
  let A := names.toFinset.filter (·∈n.primeFactors)
  have ap (r : ℕ) (hr : r∈A) := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).2).1
  have abig (r : ℕ) (hr : r∈A) : 7933≤r := by
    rcases List.mem_append.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hr).1) with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    · have := (opt r h).1; omega
  have acard : A.card≤55 := by
    have le : A.card≤names.length := (Finset.card_le_card (Finset.filter_subset (·∈n.primeFactors) names.toFinset)).trans names.toFinset_card_le
    have len : names.length=4+opts.length := by simp [names]; omega
    clear * - le len length
    omega
  have lowerP {p : ℕ} (hp : p∈P) : 49468≤p := by
    obtain ⟨pm,p2,pz,py,pf⟩ := pdata hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    by_contra! low
    exact pf (Finset.mem_union_left _ (List.mem_toFinset.mpr (gap p pr p2 dv (simple p pr p2 pz py) low)))
  have resP {p : ℕ} (hp : p∈P) : p%3=1 := by
    have lo := lowerP hp
    have pr := (Nat.mem_primeFactors.mp (pdata hp).1).1
    have np : ¬3∣p := by intro d; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d; omega
    have ns : ¬3∣p+1 := fun d => (show (3:ℕ)∉slots by decide) (openSlot hp (show 3∈C by decide) d)
    omega
  have sufficient (p : ℕ) (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1) (miss : ¬y∣p+1) : B<p := by
    by_contra! bound
    obtain ⟨pm,p2,pz,py,pf⟩ := pdata hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    have lo := lowerP hp
    have residue := resP hp
    have inL := window p pr (by omega) bound residue (by
      intro r rpr r2 d
      rcases leafOpts hp leaf rpr r2 d with rz|ry|rs
      · exact List.mem_append_right slots (List.mem_cons.mpr (Or.inl rz))
      · exact (miss (ry ▸ d)).elim
      rcases List.mem_append.mp rs with h|h
      · exact List.mem_append_left (65537::opts) h
      · exact List.mem_append_right slots (List.mem_cons_of_mem _ h)) (by
      intro q hq q2 qz ds
      by_cases qy : q=y
      · subst q; exact miss ((dvd_pow_self y (by decide : 2≠0)).trans ds)
      exact simple q hq q2 qz qy (component_divisor hn pr dv ((cp hq q2).pow_left 2)
        (by simpa only [expo (pMem hp),pow_one] using ds)))
    exact pf (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inL,pm⟩))
  have allowed (p : ℕ) (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1)
      (r : ℕ) (rpr : r.Prime) (d : r∣p+1) : r∈insert 2 (insert 223 A) := by
    by_cases r2 : r=2
    · exact Finset.mem_insert.mpr (Or.inl r2)
    by_cases rc : r=223
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl rc))
    apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
    have inNames : r∈names := by
      rcases leafOpts hp leaf rpr r2 d with rz|ry|rs
      · exact List.mem_append_left opts (by simp [rz])
      · exact List.mem_append_left opts (by simp [ry])
      rcases List.mem_append.mp rs with rs|rs
      · simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at rs
        rcases rs with bad|h|h
        · exact (rc bad).elim
        · exact List.mem_append_left opts (by simp [h])
        · exact List.mem_append_left opts (by simp [h])
      · exact List.mem_append_right _ rs
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inNames,succDiv (pdata hp).1 (by simp [expo (pMem hp)]) rpr r2 d⟩
  have tail := residueForestTail P F A yp yz
    (fun p hp => ⟨(Nat.mem_primeFactors.mp (pdata hp).1).1,(ordinary (pMem hp)).2.1⟩) fcard
    divCover
    (by
      intro p hp q hq r hr dp dq
      obtain ⟨rm,r2,rz,ry⟩ := ordinary hr
      have prime := (Nat.mem_primeFactors.mp rm).1
      exact pairOddCollision hn (pdata hp).1 (pdata hq).1 (by simp [expo (pMem hp)])
        (by simp [expo (pMem hq)]) (cp prime r2) (simple r prime r2 rz ry) dp dq) (by omega) ap abig acard sufficient allowed (fun _ h => resP h) cs budget small
  have memOf {p : ℕ} (pr : p.Prime) (pos : 0<n.factorization p) : p∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos pos.ne',hn0⟩
  have ymem := memOf yp (by omega)
  have tmem := memOf Nat.prime_two (by omega)
  have allFac : n.primeFactors=insert 2 (insert y (P∪F)) := by
    ext p
    simp only [Finset.mem_insert]
    constructor
    · intro hp
      by_cases t : p=2
      · exact Or.inl t
      by_cases u : p=y
      · exact Or.inr (Or.inl u)
      have z : p≠65537 := fun h => absent (h ▸ (Nat.mem_primeFactors.mp hp).2.1)
      exact Or.inr (Or.inr (cover hp t z u))
    · rintro (rfl|rfl|h)
      · exact tmem
      · exact ymem
      · exact (ordinary h).1
  have noY : y∉P∪F := fun h => (ordinary h).2.2.2 rfl
  have no2 : 2∉insert y (P∪F) := by
    intro h
    exact (ordinary ((Finset.mem_insert.mp h).resolve_left (by omega))).2.1 rfl
  have pc : Disjoint P F := Finset.disjoint_left.mpr (fun _ hp => (pdata hp).2.2.2.2)
  have cx : Disjoint C X := Finset.disjoint_left.mpr (fun _ hc hx => (Nat.not_lt_of_ge (cdata hc).2.2) (xdata hx).2.1)
  have red (A : Finset ℕ) (sub : A⊆P∪F) : (∏p∈A,f p)=R A := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [f,expo (sub hp)]
  have bal : (∏p∈n.primeFactors,f p)=2 := unitComponentBalance hn
  change (∏p∈n.primeFactors,f p)=2 at bal
  rw [allFac,Finset.prod_insert no2,Finset.prod_insert noY,
    Finset.prod_union pc,Finset.prod_union cx,red P (fun _ h=>pMem h),red C (fun _ h=>cMem h),
    red X (fun _ h=>xMem h),show R C=68719476736/34360432957 from coreRatioValue] at bal
  have exactG : f 2*(1:ℚ)*f y*R X*R P=34360432957/34359738368 := by
    linear_combination (34360432957/68719476736:ℚ)*bal
  have one (p : ℕ) : 1≤f p := le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg p) _))
  have rone (A : Finset ℕ) : 1≤R A := by simpa only [Finset.prod_empty] using weightsBySubset (Finset.empty_subset A)
  have componentBound {p e : ℕ} (pr : p.Prime) (le : e≤n.factorization p) : f p≤1+1/(p:ℚ)^e := by
    have h : (1:ℚ)≤p := by exact_mod_cast pr.one_le
    have pos : (0:ℚ)<p := by exact_mod_cast pr.pos
    exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ h le))
  have co1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one 2) (le_refl (1:ℚ))) (one y)
  have cnon := zero_le_one.trans co1
  have amax := componentBound Nat.prime_two ha
  have zmax : (1:ℚ)≤1+1/(65537:ℚ)^2 := by norm_num
  have ymax := componentBound yp hy
  have cmax := mul_le_mul (mul_le_mul amax zmax (zero_le_one.trans (le_refl (1:ℚ))) (by norm_num))
    ymax (zero_le_one.trans (one y)) (by norm_num)
  let M : ℚ := (1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)
  have Mpos : 0<M := lt_of_lt_of_le zero_lt_one (co1.trans cmax)
  have boundHi : R X ≤ 34360432957/34359738368 := by
    rw [←exactG]
    calc
      R X = R X*1 := by ring
      _ ≤ R X*((f 2*(1:ℚ)*f y)*R P) := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le co1 (rone P)) (zero_le_one.trans (rone X))
      _ = _ := by ring
  have lhs : M*((floorNat:ℚ)/10000000000000) ≤ M*R X := by
    calc
      _ = (floorNat:ℚ)/10000000000000*M := mul_comm _ _
      _ ≤ _ := floorCheck
      _ = (f 2*(1:ℚ)*f y*R X)*(R P*(1-b)) := by rw [←exactG]; ring
      _ ≤ (f 2*(1:ℚ)*f y*R X)*1 := mul_le_mul_of_nonneg_left tail (mul_nonneg cnon (zero_le_one.trans (rone X)))
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right cmax (zero_le_one.trans (rone X))
  have oddData {p : ℕ} (h : p∈X) : p∈n.primeFactors ∧ n.factorization p%2=1 :=
    ⟨(xdata h).1,by simp [expo (xMem h)]⟩
  refine ⟨X,Finset.filter_subset _ _,boundHi,(mul_le_mul_iff_right₀ Mpos).mp lhs,?_,?_⟩
  · intro p r hp hr pr d
    have rlo := (opt r hr).1
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,
      succDiv (oddData hp).1 (oddData hp).2 pr (by omega) d⟩
  · intro p q r hp hq ne pr r2 rz ry dp dq
    exact ne (pairOddCollision hn (oddData hp).1 (oddData hq).1 (oddData hp).2 (oddData hq).2
      (cp pr r2) (simple r pr r2 rz ry) dp dq)

set_option maxHeartbeats 1000000 in
theorem singletonByResidue {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀q, q∈({y}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423)
    (res : y%3=2) : y<8500000 := by
  by_contra! large
  have yz : y≠65537 := by omega
  obtain ⟨yp,y2,ysq⟩ := (hS y).mp (Finset.mem_singleton_self y)
  let c : ℚ := 52/75
  have cs : 34/25≤c ∨ (y%3=2 ∧ 52/75≤c) := Or.inr ⟨res,le_rfl⟩
  have hit : c*(1/(y:ℚ))≤816/10000000000 := by
    have lower : (8500000:ℚ)≤y := by exact_mod_cast large
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<8500000) lower
    dsimp [c]
    linarith only [inv]
  let opts : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have notOpt : y∉opts := by
    intro mem
    have ok := (show ∀p∈opts,p%3=1 by decide) y mem
    omega
  have opt (r : ℕ) (hr : r∈opts) : 19423<r ∧ r≤64000000000 ∧ r≠65537 ∧ r≠y := by
    obtain ⟨l,b,z⟩ := (show ∀p∈opts,19423<p ∧ p≤64000000000 ∧ p≠65537 by decide) r hr
    exact ⟨l,b,z,fun eq=>notOpt (eq ▸ hr)⟩
  have simple (r : ℕ) (pr : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) : ¬r^2∣n := by
    intro sq
    exact ry (Finset.mem_singleton.mp ((hS r).mpr ⟨pr,r2,sq⟩))
  have nn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have absent : ¬65537∣n := by
    intro f
    have prime : Nat.Prime 65537 := by norm_num
    have square : ¬65537^2∣n := fun sq => yz.symm (Finset.mem_singleton.mp ((hS 65537).mpr ⟨prime,by decide,sq⟩))
    have one : n.factorization 65537=1 := by
      have pos := prime.factorization_pos_of_dvd nn f
      have le := mt (prime.pow_dvd_iff_le_factorization nn).mpr square
      omega
    have stop := no_second_source (d:=1) (s:=3) hn prime f (by decide : (65537:ℕ)≠5)
      (by norm_num : Nat.Prime 5) (known 5 (by decide)) (simple 5 (by norm_num) (by decide) (by decide) (by omega))
      (by decide) (by decide) (simple 3 Nat.prime_three (by decide) (by decide) (by omega)) (by decide)
    exact stop (by rw [one])
  have ey := (yp.pow_dvd_iff_le_factorization nn).mp ysq
  have en2 : 48≤n.factorization 2 := by simpa [Nat.factorization_def _ Nat.prime_two] using ha
  have narrow (q : ℕ) (pr : q.Prime) (n2 : q≠2) (d : q∣n) (sq : ¬q^2∣n) (ub : q<49468) :
      q∈([3,5,7,19,31,223,607,3967,7933,19423]: List ℕ) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using (gap q pr d sq ub).resolve_left n2
  have yl : (8500000:ℚ)≤y := by exact_mod_cast large
  have i2 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<(8500000:ℚ)^2) (pow_le_pow_left₀ (by norm_num) yl 2)
  have budget : 2*((10+opts.length:ℕ):ℚ)/64000000001+12/64000000001+
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573)+c*(1/(y:ℚ))≤84/1000000000 := by
    rw [show opts.length=43 by decide]
    norm_num at hit ⊢
    linarith only [hit]
  have floorCheck : (10000201301987:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-84/1000000000) := by
    norm_num at i2 ⊢
    linarith only [i2]
  obtain ⟨X,sub,hi,lo,need,clash⟩ := singletonWindowConstraints opts hn en2 absent yp ey (by omega) yz simple known opt
    (by decide) narrow pairWindow64000000000 cs (b:=84/1000000000)
    (by simpa only [Nat.cast_ofNat,show (64000000000:ℚ)+1=64000000001 by norm_num] using budget) (by norm_num) floorCheck
  apply canonicalGap X sub hi lo need
  intro p q r hp hq ne pr r2 rz mem dp dq
  have ry : r≠y := by
    intro eq
    subst r
    rcases List.mem_append.mp mem with hs|ho
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs; omega
    · exact notOpt ho
  exact clash hp hq ne pr r2 rz ry dp dq

end Window1052
end OMA.Erdos1052SingletonFermat

namespace FermatSmall1052

def sqResidue (z : ℕ) : ℕ → ℕ
  | 0 => 2 % z
  | k+1 => let t := sqResidue z k; t*t % z

theorem sqResidue_correct (z k : ℕ) : sqResidue z k = (2:ℕ)^(2^k) % z := by
  induction k with
  | zero => simp [sqResidue]
  | succ k ih =>
    rw [sqResidue,ih,pow_succ (2:ℕ) k,pow_mul,pow_two]
    exact (Nat.mul_mod _ _ _).symm

theorem dvdOfResidue {k m : ℕ} (pos : 1 < m) (value : sqResidue m k = m - 1) : m ∣ Nat.fermatNumber k := by
  apply Nat.dvd_of_mod_eq_zero
  unfold Nat.fermatNumber
  rw [Nat.add_mod,←sqResidue_correct,Nat.mod_eq_of_lt pos,value,Nat.sub_add_cancel (by omega),Nat.mod_self]

def hit (k z : ℕ) : Bool := z%3==2 && sqResidue z k==z-1

theorem hit_true {k z : ℕ} (pos : 1<z) (res : z%3=2) (div : z∣Nat.fermatNumber k) : hit k z=true := by
  have d := Nat.mod_eq_zero_of_dvd div
  change ((2:ℕ)^2^k+1)%z=0 at d
  rw [Nat.add_mod,Nat.mod_eq_of_lt pos] at d
  have b := Nat.mod_lt ((2:ℕ)^(2^k)) (by omega : 0<z)
  have r : (2:ℕ)^(2^k)%z+1=z := by
    by_contra ne
    have small : (2:ℕ)^(2^k)%z+1<z := by omega
    rw [Nat.mod_eq_of_lt small] at d
    omega
  simp [hit,res,sqResidue_correct,show (2:ℕ)^(2^k)%z=z-1 by omega]

def options (k : ℕ) : List ℕ :=
  if k=9 then [2424833] else if k=11 then [974849] else if k=12 then [114689] else []

def examine (k z : ℕ) : Bool := !hit k z || (options k).contains z

def intervalOK (k scale start : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => examine k (1+scale*(start+t)) && intervalOK k scale start t

theorem intervalSound {k scale start count j : ℕ} (ok : intervalOK k scale start count=true)
    (lo : start≤j) (hi : j<start+count) (h : hit k (1+scale*j)=true) :
    1+scale*j∈options k := by
  induction count with
  | zero => omega
  | succ t ih =>
    obtain ⟨last,prev⟩ : examine k (1+scale*(start+t))=true ∧ intervalOK k scale start t=true :=
      by simpa only [intervalOK,Bool.and_eq_true] using ok
    by_cases edge : j=start+t
    · subst j
      simpa [examine,h] using last
    · exact ih prev (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem blocks8 :
    intervalOK 8 1024 0 512=true ∧
    intervalOK 8 1024 512 512=true ∧
    intervalOK 8 1024 1024 512=true ∧
    intervalOK 8 1024 1536 512=true ∧
    intervalOK 8 1024 2048 512=true ∧
    intervalOK 8 1024 2560 512=true ∧
    intervalOK 8 1024 3072 512=true ∧
    intervalOK 8 1024 3584 512=true ∧
    intervalOK 8 1024 4096 512=true ∧
    intervalOK 8 1024 4608 512=true ∧
    intervalOK 8 1024 5120 512=true ∧
    intervalOK 8 1024 5632 512=true ∧
    intervalOK 8 1024 6144 512=true ∧
    intervalOK 8 1024 6656 512=true ∧
    intervalOK 8 1024 7168 512=true ∧
    intervalOK 8 1024 7680 512=true ∧
    intervalOK 8 1024 8192 109=true := by
  decide

private theorem cover8 (j : ℕ) (bound : j<8301) (h : hit 8 (1+1024*j)=true) : 1+1024*j∈options 8 := by
  by_cases h0 : j<512
  · exact intervalSound blocks8.1 (by omega) (by omega) h
  by_cases h1 : j<1024
  · exact intervalSound blocks8.2.1 (by omega) (by omega) h
  by_cases h2 : j<1536
  · exact intervalSound blocks8.2.2.1 (by omega) (by omega) h
  by_cases h3 : j<2048
  · exact intervalSound blocks8.2.2.2.1 (by omega) (by omega) h
  by_cases h4 : j<2560
  · exact intervalSound blocks8.2.2.2.2.1 (by omega) (by omega) h
  by_cases h5 : j<3072
  · exact intervalSound blocks8.2.2.2.2.2.1 (by omega) (by omega) h
  by_cases h6 : j<3584
  · exact intervalSound blocks8.2.2.2.2.2.2.1 (by omega) (by omega) h
  by_cases h7 : j<4096
  · exact intervalSound blocks8.2.2.2.2.2.2.2.1 (by omega) (by omega) h
  by_cases h8 : j<4608
  · exact intervalSound blocks8.2.2.2.2.2.2.2.2.1 (by omega) (by omega) h
  by_cases h9 : j<5120
  · exact intervalSound blocks8.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega) h
  by_cases h10 : j<5632
  · exact intervalSound blocks8.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega) h
  by_cases h11 : j<6144
  · exact intervalSound blocks8.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega) h
  by_cases h12 : j<6656
  · exact intervalSound blocks8.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega) h
  by_cases h13 : j<7168
  · exact intervalSound blocks8.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega) h
  by_cases h14 : j<7680
  · exact intervalSound blocks8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega) h
  by_cases h15 : j<8192
  · exact intervalSound blocks8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega) h
  exact intervalSound blocks8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by omega) (by omega) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem blocks9 :
    intervalOK 9 2048 0 512=true ∧
    intervalOK 9 2048 512 512=true ∧
    intervalOK 9 2048 1024 512=true ∧
    intervalOK 9 2048 1536 512=true ∧
    intervalOK 9 2048 2048 512=true ∧
    intervalOK 9 2048 2560 512=true ∧
    intervalOK 9 2048 3072 512=true ∧
    intervalOK 9 2048 3584 512=true ∧
    intervalOK 9 2048 4096 55=true := by
  decide

private theorem cover9 (j : ℕ) (bound : j<4151) (h : hit 9 (1+2048*j)=true) : 1+2048*j∈options 9 := by
  by_cases h0 : j<512
  · exact intervalSound blocks9.1 (by omega) (by omega) h
  by_cases h1 : j<1024
  · exact intervalSound blocks9.2.1 (by omega) (by omega) h
  by_cases h2 : j<1536
  · exact intervalSound blocks9.2.2.1 (by omega) (by omega) h
  by_cases h3 : j<2048
  · exact intervalSound blocks9.2.2.2.1 (by omega) (by omega) h
  by_cases h4 : j<2560
  · exact intervalSound blocks9.2.2.2.2.1 (by omega) (by omega) h
  by_cases h5 : j<3072
  · exact intervalSound blocks9.2.2.2.2.2.1 (by omega) (by omega) h
  by_cases h6 : j<3584
  · exact intervalSound blocks9.2.2.2.2.2.2.1 (by omega) (by omega) h
  by_cases h7 : j<4096
  · exact intervalSound blocks9.2.2.2.2.2.2.2.1 (by omega) (by omega) h
  exact intervalSound blocks9.2.2.2.2.2.2.2.2 (by omega) (by omega) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem blocks10 :
    intervalOK 10 4096 0 512=true ∧
    intervalOK 10 4096 512 512=true ∧
    intervalOK 10 4096 1024 512=true ∧
    intervalOK 10 4096 1536 512=true ∧
    intervalOK 10 4096 2048 28=true := by
  decide

private theorem cover10 (j : ℕ) (bound : j<2076) (h : hit 10 (1+4096*j)=true) : 1+4096*j∈options 10 := by
  by_cases h0 : j<512
  · exact intervalSound blocks10.1 (by omega) (by omega) h
  by_cases h1 : j<1024
  · exact intervalSound blocks10.2.1 (by omega) (by omega) h
  by_cases h2 : j<1536
  · exact intervalSound blocks10.2.2.1 (by omega) (by omega) h
  by_cases h3 : j<2048
  · exact intervalSound blocks10.2.2.2.1 (by omega) (by omega) h
  exact intervalSound blocks10.2.2.2.2 (by omega) (by omega) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem blocks11 :
    intervalOK 11 8192 0 512=true ∧
    intervalOK 11 8192 512 512=true ∧
    intervalOK 11 8192 1024 14=true := by
  decide

private theorem cover11 (j : ℕ) (bound : j<1038) (h : hit 11 (1+8192*j)=true) : 1+8192*j∈options 11 := by
  by_cases h0 : j<512
  · exact intervalSound blocks11.1 (by omega) (by omega) h
  by_cases h1 : j<1024
  · exact intervalSound blocks11.2.1 (by omega) (by omega) h
  exact intervalSound blocks11.2.2 (by omega) (by omega) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem blocks12 :
    intervalOK 12 16384 0 512=true ∧
    intervalOK 12 16384 512 7=true := by
  decide

private theorem cover12 (j : ℕ) (bound : j<519) (h : hit 12 (1+16384*j)=true) : 1+16384*j∈options 12 := by
  by_cases h0 : j<512
  · exact intervalSound blocks12.1 (by omega) (by omega) h
  exact intervalSound blocks12.2 (by omega) (by omega) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem block13_0 : intervalOK 13 32768 0 260=true := by decide

private theorem cover13 (j : ℕ) (bound : j<260) (h : hit 13 (1+32768*j)=true) : 1+32768*j∈options 13 := by
  exact intervalSound block13_0 (by omega) (by omega) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem block14_0 : intervalOK 14 65536 0 130=true := by decide

private theorem cover14 (j : ℕ) (bound : j<130) (h : hit 14 (1+65536*j)=true) : 1+65536*j∈options 14 := by
  exact intervalSound block14_0 (by omega) (by omega) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem block15_0 : intervalOK 15 131072 0 65=true := by decide

private theorem cover15 (j : ℕ) (bound : j<65) (h : hit 15 (1+131072*j)=true) : 1+131072*j∈options 15 := by
  exact intervalSound block15_0 (by omega) (by omega) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem block16_0 : intervalOK 16 262144 0 33=true := by decide

private theorem cover16 (j : ℕ) (bound : j<33) (h : hit 16 (1+262144*j)=true) : 1+262144*j∈options 16 := by
  exact intervalSound block16_0 (by omega) (by omega) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem block17_0 : intervalOK 17 524288 0 17=true := by decide

private theorem cover17 (j : ℕ) (bound : j<17) (h : hit 17 (1+524288*j)=true) : 1+524288*j∈options 17 := by
  exact intervalSound block17_0 (by omega) (by omega) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem block18_0 : intervalOK 18 1048576 0 9=true := by decide

private theorem cover18 (j : ℕ) (bound : j<9) (h : hit 18 (1+1048576*j)=true) : 1+1048576*j∈options 18 := by
  exact intervalSound block18_0 (by omega) (by omega) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem block19_0 : intervalOK 19 2097152 0 5=true := by decide

private theorem cover19 (j : ℕ) (bound : j<5) (h : hit 19 (1+2097152*j)=true) : 1+2097152*j∈options 19 := by
  exact intervalSound block19_0 (by omega) (by omega) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem block20_0 : intervalOK 20 4194304 0 3=true := by decide

private theorem cover20 (j : ℕ) (bound : j<3) (h : hit 20 (1+4194304*j)=true) : 1+4194304*j∈options 20 := by
  exact intervalSound block20_0 (by omega) (by omega) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem block21_0 : intervalOK 21 8388608 0 2=true := by decide

private theorem cover21 (j : ℕ) (bound : j<2) (h : hit 21 (1+8388608*j)=true) : 1+8388608*j∈options 21 := by
  exact intervalSound block21_0 (by omega) (by omega) h

set_option maxHeartbeats 600000 in
theorem possibilities {k z : ℕ} (pos : 1<z) (cap : z<8500000) (low : 8≤k) (high : k≤21)
    (res : z%3=2) (fermat : z∣Nat.fermatNumber k) (cong : 2^(k+2)∣z-1) :
    (k=9 ∧ z=2424833) ∨ (k=11 ∧ z=974849) ∨ (k=12 ∧ z=114689) := by
  obtain ⟨j,hj⟩ := cong
  have zeq : z=1+2^(k+2)*j := by omega
  have ok := hit_true pos res fermat
  have mem : z∈options k := by
    clear hj pos res fermat
    interval_cases k
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover8 j (by omega) ok
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover9 j (by omega) ok
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover10 j (by omega) ok
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover11 j (by omega) ok
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover12 j (by omega) ok
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover13 j (by omega) ok
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover14 j (by omega) ok
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover15 j (by omega) ok
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover16 j (by omega) ok
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover17 j (by omega) ok
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover18 j (by omega) ok
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover19 j (by omega) ok
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover20 j (by omega) ok
    · norm_num at zeq
      rw [zeq] at ok ⊢
      exact cover21 j (by omega) ok
  by_cases k9 : k=9
  · exact Or.inl ⟨k9,by simpa [options,k9] using mem⟩
  by_cases k11 : k=11
  · exact Or.inr (Or.inl ⟨k11,by simpa [options,k11] using mem⟩)
  by_cases k12 : k=12
  · exact Or.inr (Or.inr ⟨k12,by simpa [options,k12] using mem⟩)
  simp [options,k9,k11,k12] at mem

end FermatSmall1052

namespace SingleFermat1052

open OMA.Erdos1052SingletonFermat
open OMA.Erdos1052SingletonFermat.Window1052 (singletonByResidue)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 750000 in
theorem impossible {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p∈({z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (large : 25000≤z)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (ha : 48≤padicValNat 2 n) (dyadic : 256∣padicValNat 2 n)
    (gap : ∀q:ℕ,q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423) : False := by
  have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have e2 : 48≤n.factorization 2 := by simpa [Nat.factorization_def _ Nat.prime_two] using ha
  have t2 : 2∣n := Nat.dvd_of_factorization_pos (by omega : n.factorization 2≠0)
  have t5 := known 5 (by decide)
  have ordinary {r : ℕ} (pr : r.Prime) (r2 : r≠2) (rz : r≠z) : ¬r^2∣n :=
    fun sq => rz (Finset.mem_singleton.mp ((hS r).mpr ⟨pr,r2,sq⟩))
  have expOne {p : ℕ} (pr : p.Prime) (pn : p∣n) (p2 : p≠2) (pz : p≠z) : n.factorization p=1 := by
    have pos := pr.factorization_pos_of_dvd n0 pn
    have lim := mt (pr.pow_dvd_iff_le_factorization n0).mpr (ordinary pr p2 pz)
    omega
  have residueClash (m : ℕ) (md : m∣n) (rm : m%3=2) (odd : ¬2∣m) (no5 : ¬5∣m) (noz : ¬z∣m) : False := by
    obtain ⟨p,pr,pd,res⟩ := exists_prime_mod3 m rm
    have pn := pd.trans md
    have one := expOne pr pn (fun h=>odd (h ▸ pd)) (fun h=>noz (h ▸ pd))
    have stop := no_second_source (d:=1) (s:=3) (r:=5) hn pr pn (fun h=>no5 (h ▸ pd))
      (by norm_num : Nat.Prime 5) t5 (ordinary (by norm_num) (by decide) (by omega))
      (by decide) (by decide) (ordinary Nat.prime_three (by decide) (by omega))
      (by simpa only [pow_one] using (show 3∣p+1 by omega))
    exact stop (by rw [one])
  obtain ⟨k,t,w,klo,ot,ka,ws,wr,wf,wc⟩ := high_fermat_factor hn hS
    (fun p hp=> (Finset.mem_singleton.mp hp) ▸ large) t2 t5
    (dvd_trans (by decide : 128∣256) dyadic) (by omega)
  have wz := Finset.mem_singleton.mp ws
  subst w
  have small := singletonByResidue hn hS known ha gap wr
  have kl : 8≤k := by
    by_contra! h
    have eq7 : k=7 := by omega
    obtain ⟨u,hu⟩ := ot
    rw [ka,eq7,hu] at dyadic
    norm_num at dyadic
    omega
  have ku : k≤21 := by
    by_contra! h
    have pw : (2:ℕ)^24≤2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have dv := Nat.le_of_dvd (by omega : 0<z-1) wc
    norm_num at pw
    omega
  have fn : Nat.fermatNumber k∣n := by
    apply component_divisor hn Nat.prime_two t2 (Nat.coprime_two_right.mpr (Nat.odd_fermatNumber k))
    have root := ot.nat_add_dvd_pow_add_pow ((2:ℕ)^(2^k)) 1
    rw [one_pow,←pow_mul,←ka] at root
    simpa only [Nat.fermatNumber,Nat.factorization_def _ Nat.prime_two] using root
  rcases FermatSmall1052.possibilities (by omega) small kl ku wr wf wc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply residueClash 7455602825647884208337395736200454918783366342657
      ((show 7455602825647884208337395736200454918783366342657∣Nat.fermatNumber 9 by apply FermatSmall1052.dvdOfResidue (by decide); decide).trans fn)
      (by decide) (by decide) (by decide) (by decide)
  · have pn : 319489∣n := (show 319489∣Nat.fermatNumber 11 by apply FermatSmall1052.dvdOfResidue (by decide); decide).trans fn
    have pr : Nat.Prime 319489 := by norm_num
    have one := expOne pr pn (by decide) (by decide)
    have stop := no_second_source (d:=1) (s:=5) hn pr pn (by decide : (319489:ℕ)≠19)
      (by norm_num : Nat.Prime 19) (known 19 (by decide)) (ordinary (by norm_num) (by decide) (by decide))
      (by decide) (by decide) (ordinary (by norm_num : Nat.Prime 5) (by decide) (by decide)) (by decide)
    exact stop (by rw [one])
  · apply residueClash 26017793 ((show 26017793∣Nat.fermatNumber 12 by apply FermatSmall1052.dvdOfResidue (by decide); decide).trans fn)
      (by decide) (by decide) (by decide) (by decide)

end SingleFermat1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 := by
  refine ⟨0,?_⟩
  intro n hn _ S hS _ _ _ h3 h5 h7 h19 _ _ _ h31 h223 h607 h3967 h48 _ hge _
    h7933 h19423 hgap _ _ hcard h256
  obtain ⟨z,sz⟩ := Finset.card_eq_one.mp hcard
  subst S
  have known : ∀t∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),t∣n := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h19
    · exact h31
    · exact h223
    · exact h607
    · exact h3967
    · exact h7933
    · exact h19423
  exact (SingleFermat1052.impossible hn hS (hge z (Finset.mem_singleton_self z)) known h48 h256 hgap).elim
