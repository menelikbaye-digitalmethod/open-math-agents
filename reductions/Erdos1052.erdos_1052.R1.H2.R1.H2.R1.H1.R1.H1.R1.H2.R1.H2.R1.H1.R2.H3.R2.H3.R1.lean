import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R2

/-! For the ten prescribed simple primes in the 19423 family, the reciprocal sum
of the repeated odd primes other than 65537 exceeds one billionth. The window
and forest estimates below are from @jaredsaintaubin (#39881), following
@computerfreak97 (desk note 201774). We allow 65537 to be absent, which makes
the estimate independent of the Fermat index or any particular repeated prime.
Combining it with the admissibility product bounds the number of repeated
primes, and bounds the least repeated prime outside 65537. At indices at least 50,
this least prime is too small to divide the binary component. Its full power
therefore comes from other odd components. It suffices to bound the odd
cofactor at fixed index and to bound the high indices in this latter case. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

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

/-- The product of the geometric series at 2, 65537 and the other primes stays
below 2.1 whenever the reciprocal sum of the other primes is at most a billionth. -/
lemma extraEuler (E : Finset ℕ) (ep : ∀ r ∈ E, r.Prime) (et : 2 ∉ E) (ez : 65537 ∉ E)
    (mass : ∑ r ∈ E, 1/(r:ℚ) ≤ 1/1000000000) :
    (∏ r ∈ insert 2 (insert 65537 E), (r:ℚ)/((r:ℚ)-1)) ≤ 21/10 := by
  have pos (r : ℕ) (hr : r∈E) : (1:ℚ)<r := by exact_mod_cast (ep r hr).one_lt
  have per (r : ℕ) (hr : r∈E) : 1/((r:ℚ)-1) ≤ 2*(1/(r:ℚ)) := by
    have h : (2:ℚ) ≤ r := by exact_mod_cast (ep r hr).two_le
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have sum : (∑ r ∈ E, 1/((r:ℚ)-1)) ≤ 2/1000000000 := by
    have h := Finset.sum_le_sum per
    rw [←Finset.mul_sum] at h
    linarith
  have prod := prod_one_add_le_inv_one_sub E (fun r => 1/((r:ℚ)-1))
    (fun r hr => one_div_nonneg.mpr (sub_nonneg.mpr (pos r hr).le)) (by linarith)
  have up : (∏r∈E,(r:ℚ)/((r:ℚ)-1)) ≤ 1/(1-2/1000000000) := by
    calc
      _ = ∏r∈E,(1+1/((r:ℚ)-1)) := by
        apply Finset.prod_congr rfl
        intro r hr
        have h := pos r hr
        field_simp [show (r:ℚ)-1 ≠ 0 by linarith]
        ring
      _ ≤ _ := prod.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  rw [Finset.prod_insert (by simp [et] : 2 ∉ insert 65537 E), Finset.prod_insert ez]
  norm_num at up ⊢
  linarith

/-- Assign each exceptional leaf to one of its large repeated divisors. For
a fixed divisor t, the quotients (p+1)/t are distinct smooth numbers. -/
theorem additionalCharge (T E : Finset ℕ) (ep : ∀ r ∈ E, r.Prime)
    (et : 2 ∉ E) (ez : 65537 ∉ E)
    (mass : ∑ r ∈ E, 1/(r:ℚ) ≤ 1/1000000000)
    (hit : ∀ p ∈ T, ∃ t ∈ E, t ∣ p+1)
    (smooth : ∀ p ∈ T, ∀ q : ℕ, q.Prime → q ∣ p+1 → q ∈ insert 2 (insert 65537 E)) :
    ∑ p ∈ T, 2/((p:ℚ)+1) ≤ (21/5)*(1/1000000000) := by
  classical
  let f (p : ℕ) := if hp : p∈T then (hit p hp).choose else 1
  have hf (p : ℕ) (hp : p ∈ T) : f p ∈ E ∧ f p ∣ p+1 := by simpa [f,hp] using (hit p hp).choose_spec
  let N := insert 2 (insert 65537 E)
  have nprime (r : ℕ) (hr : r ∈ N) : r.Prime := by
    rcases Finset.mem_insert.mp hr with h|h
    · subst r; decide
    rcases Finset.mem_insert.mp h with h|h
    · subst r; norm_num
    · exact ep r h
  have fiber (t : ℕ) (ht : t ∈ E) :
      (∑p∈T.filter (fun p => f p=t), 2/((p:ℚ)+1)) ≤ (21/5)*(1/(t:ℚ)) := by
    let F := T.filter (fun p => f p=t)
    let v := fun p : ℕ => (p+1)/t
    have ht0 := (ep t ht).pos
    have eq (p : ℕ) (hp : p∈F) : t*v p=p+1 := by
      obtain ⟨hpT,he⟩ := Finset.mem_filter.mp hp
      have hd := (hf p hpT).2
      rw [he] at hd
      exact Nat.mul_div_cancel' hd
    have inj : Set.InjOn v F := by
      intro p hp q hq hv
      have he := congrArg (t*·) hv
      simpa [eq p hp,eq q hq] using he
    have vu (u : ℕ) (hu : u∈F.image v) : u≠0 ∧ ∀ r : ℕ, r.Prime → r∣u → r∈N := by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
      have he := eq p hp
      constructor
      · intro h; rw [h,mul_zero] at he; omega
      · intro r hr hd
        exact smooth p (Finset.mem_filter.mp hp).1 r hr (he ▸ dvd_mul_of_dvd_right hd t)
    have sm := (smooth_recip N nprime _ vu).trans (extraEuler E ep et ez mass)
    have heq (p : ℕ) (hp : p ∈ F) : 2/((p:ℚ)+1) = (2/(t:ℚ))*(1/(v p:ℚ)) := by
      have eql : (t:ℚ)*(v p:ℚ)=(p:ℚ)+1 := by exact_mod_cast eq p hp
      rw [←eql]; ring
    change (∑p∈F, _) ≤ _
    calc
      _ = (2/(t:ℚ))*∑u∈F.image v, 1/(u:ℚ) := by
        rw [Finset.sum_image inj,Finset.mul_sum]
        exact Finset.sum_congr rfl heq
      _ ≤ (2/(t:ℚ))*(21/10) := mul_le_mul_of_nonneg_left sm (by positivity)
      _ = _ := by ring
  rw [← Finset.sum_fiberwise_of_maps_to (g:=f) (t:=E) (fun p hp => (hf p hp).1)]
  calc
    _ ≤ ∑t∈E,(21/5)*(1/(t:ℚ)) := Finset.sum_le_sum fiber
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left mass (by norm_num)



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

/-- Every finite selection of distinct pairs is bounded by the product of the
two geometric series, even if the selection is not a full rectangle. -/
lemma pairGeom (F : Finset (ℕ × ℕ)) {x y : ℚ} (hx : 0≤x) (hx1 : x<1)
    (hy : 0≤y) (hy1 : y<1) :
    ∑ ij ∈ F, x^ij.1*y^ij.2 ≤ (1/(1-x))*(1/(1-y)) := by
  let A := F.image Prod.fst
  let B := F.image Prod.snd
  have hs : F ⊆ A ×ˢ B := by
    intro t ht
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_image_of_mem _ ht⟩
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun ij : ℕ×ℕ => x^ij.1*y^ij.2)
    hs (fun ij _ _ => mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _))
  apply bound.trans
  calc
    _ = (∑ i ∈ A, x^i)*(∑ j ∈ B, y^j) := by rw [Finset.sum_product,Finset.sum_mul]; simp [Finset.mul_sum]
    _ ≤ _ := mul_le_mul (finiteGeom A hx hx1) (finiteGeom B hy hy1)
      (Finset.sum_nonneg (fun _ _ => pow_nonneg hy _)) (by positivity)

/-- Sum all shifts above a pair of lower exponent limits. A number determines
at most one point of each shifted rectangle, which is what permits this bound. -/
lemma rectangleCharge (T : Finset ℕ) (v : ℕ → ℕ × ℕ) (a b : ℕ)
    (shape : ∀ p ∈ T, p+1 = 2^(v p).1 * 65537^(v p).2)
    (minimum : ∀ p ∈ T, a ≤ (v p).1 ∧ b ≤ (v p).2) :
    ∑ p ∈ T, (2/((p:ℚ)+1)) ≤ (2/((2:ℚ)^a*65537^b))*(2*(65537/65536)) := by
  let f := fun p : ℕ => ((v p).1-a, (v p).2-b)
  have inj : Set.InjOn f T := by
    intro p hp q hq eq
    have h1 := congrArg Prod.fst eq
    have h2 := congrArg Prod.snd eq
    change (v p).1-a=(v q).1-a at h1
    change (v p).2-b=(v q).2-b at h2
    obtain ⟨hp1,hp2⟩ := minimum p hp
    obtain ⟨hq1,hq2⟩ := minimum q hq
    have e1 : (v p).1=(v q).1 := by omega
    have e2 : (v p).2=(v q).2 := by omega
    have sp := shape p hp
    rw [e1,e2,← shape q hq] at sp
    omega
  have term (p : ℕ) (hp : p ∈ T) : (2/((p:ℚ)+1)) =
      (2/((2:ℚ)^a*65537^b))*((1/2:ℚ)^(f p).1*(1/65537:ℚ)^(f p).2) := by
    have base : (p:ℚ)+1=(2:ℚ)^(v p).1*65537^(v p).2 := by exact_mod_cast shape p hp
    obtain ⟨h1,h2⟩ := minimum p hp
    have e1 : (2:ℚ)^(v p).1=2^a*2^(f p).1 := by rw [←pow_add]; congr 1; dsimp [f]; omega
    have e2 : (65537:ℚ)^(v p).2=65537^b*65537^(f p).2 := by rw [←pow_add]; congr 1; dsimp [f]; omega
    rw [base,e1,e2]
    simp only [one_div,inv_pow]
    ring
  calc
    _ = (2/((2:ℚ)^a*65537^b)) *
        ∑ ij ∈ T.image f, (1/2:ℚ)^ij.1 * (1/65537:ℚ)^ij.2 := by
      rw [Finset.sum_image inj, Finset.mul_sum]
      exact Finset.sum_congr rfl term
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := pairGeom (T.image f) (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num : (1/2:ℚ)<1)
        (by norm_num : (0:ℚ) ≤ 1/65537) (by norm_num : (1/65537:ℚ)<1)
      norm_num at h ⊢
      exact h

/-- All pure leaves beyond one billion have total charge below nine billionths. -/
theorem pureCharge (T : Finset ℕ) (big : ∀ p ∈ T, 1000000000 < p)
    (shape : ∀ p ∈ T, ∃ i j : ℕ, 1 ≤ i ∧ p+1=2^i*65537^j) :
    ∑ p ∈ T, (2/((p:ℚ)+1)) ≤ 9/1000000000 := by
  classical
  let v (p : ℕ) : ℕ × ℕ :=
    if hp : p ∈ T then ((shape p hp).choose,(shape p hp).choose_spec.choose) else (0,0)
  have hv (p : ℕ) (hp : p ∈ T) : 1 ≤ (v p).1 ∧ p+1 = 2^(v p).1 * 65537^(v p).2 := by
    dsimp only [v]
    rw [dif_pos hp]
    exact (shape p hp).choose_spec.choose_spec
  let A := T.filter (fun p => (v p).2 = 0)
  let U := T.filter (fun p => ¬ (v p).2 = 0)
  let B := U.filter (fun p => (v p).2 = 1)
  let C := U.filter (fun p => ¬ (v p).2 = 1)
  have sa : A ⊆ T := Finset.filter_subset _ _
  have su : U ⊆ T := Finset.filter_subset _ _
  have sb : B ⊆ T := (Finset.filter_subset _ _).trans su
  have sc : C ⊆ T := (Finset.filter_subset _ _).trans su
  have ba := rectangleCharge A v 30 0 (fun p hp => (hv p (sa hp)).2) (by
    intro p hp
    refine ⟨?_,Nat.zero_le _⟩
    have he := (hv p (sa hp)).2
    rw [(Finset.mem_filter.mp hp).2,pow_zero,mul_one] at he
    have hb := big p (sa hp)
    by_contra! h
    have hu : (2:ℕ)^(v p).1 ≤ 2^29 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hu
    omega)
  have bb := rectangleCharge B v 14 1 (fun p hp => (hv p (sb hp)).2) (by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).2
    change (v p).2=1 at h1
    refine ⟨?_,h1.ge⟩
    have he := (hv p (sb hp)).2
    rw [h1,pow_one] at he
    have hbig := big p (sb hp)
    by_contra! h
    have hu : (2:ℕ)^(v p).1 ≤ 2^13 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hu
    omega)
  have bc := rectangleCharge C v 1 2 (fun p hp => (hv p (sc hp)).2) (by
    intro p hp
    have h := Finset.mem_filter.mp hp
    have h' := Finset.mem_filter.mp h.1
    have h0 : (v p).2 ≠ 0 := h'.2
    have h1 : (v p).2 ≠ 1 := h.2
    exact ⟨(hv p (sc hp)).1, by omega⟩)
  have splitA : (∑ p ∈ A, (2/((p:ℚ)+1)))+(∑ p ∈ U, (2/((p:ℚ)+1)))=∑ p ∈ T, (2/((p:ℚ)+1)) :=
    Finset.sum_filter_add_sum_filter_not T _ (fun p : ℕ => 2/((p:ℚ)+1))
  have splitB : (∑ p ∈ B, (2/((p:ℚ)+1)))+(∑ p ∈ C, (2/((p:ℚ)+1)))=∑ p ∈ U, (2/((p:ℚ)+1)) :=
    Finset.sum_filter_add_sum_filter_not U _ (fun p : ℕ => 2/((p:ℚ)+1))
  rw [← splitA,← splitB]
  exact (add_le_add ba (add_le_add bb bc)).trans (by norm_num)

lemma coreRatioValue : (∏ p ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ).toFinset,
    (1+1/(p:ℚ))) = 68719476736/34360432957 := by
  change (∏ p ∈ ({3,5,7,19,31,223,607,3967,7933,19423} : Finset ℕ), (1+1/(p:ℚ))) = _
  norm_num [Finset.prod_insert]

/-- The numerical exclusion only needs containment, prime-factor closure, and the
uniqueness of the simple factor used by two successors. -/
theorem numericalExclusion (X : Finset ℕ) (sub : X ⊆ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ).toFinset)
    (clash : ∀ {p q r : ℕ}, p ∈ X → p ≠ q → r.Prime → r ≠ 2 → r ≠ 65537 →
      r ∣ p+1 → r ∣ q+1 → q ∉ X)
    (requiresChild : ∀ {p r : ℕ}, r ∉ X → r ∈ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) → r.Prime →
      r ≠ 2 → r ≠ 65537 → r ∣ p+1 → p ∉ X) :
    ¬ ((50001007:ℚ)/50000000 ≤ ∏p∈X,(1+1/(p:ℚ)) ∧
       (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368) := by
  let candidates : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
  let weight (p : ℕ) : ℚ := 1+1/(p:ℚ)
  let ratio (X : Finset ℕ) : ℚ := ∏ p ∈ X, weight p
  have ratioDef (X : Finset ℕ) : ratio X = ∏ p ∈ X, weight p := rfl

  let upperGap : ℚ := 34360432957/34359738368
  let lowerGap : ℚ := 50001007/50000000

  let listRatio (L : List ℕ) : ℚ := L.foldr (fun p rest => weight p * rest) 1
  have listRatioNil : listRatio [] = 1 := rfl
  have listRatioCons (p : ℕ) (ps : List ℕ) : listRatio (p::ps) = weight p * listRatio ps := rfl

  have ratio_list {L : List ℕ} (nd : L.Nodup) : ratio L.toFinset = listRatio L := by
    induction L with
    | nil => simp [ratio,listRatioNil]
    | cons p ps ih =>
      obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
      have hmem : p ∉ ps.toFinset := by simpa using h
      change ∏ q ∈ (p :: ps).toFinset, weight q = _
      rw [List.toFinset_cons, Finset.prod_insert hmem, ← ratioDef, ih nd, listRatioCons]

  have weight_ge_one (p : ℕ) : 1 ≤ weight p := by
    unfold weight
    have h : 0 ≤ 1/(p:ℚ) := by positivity
    linarith

  have ratio_mono {X Y : Finset ℕ} (h : X ⊆ Y) : ratio X ≤ ratio Y :=
    Finset.prod_le_prod_of_subset_of_one_le h (fun i _ => le_trans zero_le_one (weight_ge_one i))
      (fun i _ _ => weight_ge_one i)

  change ¬ (lowerGap ≤ ratio X ∧ ratio X ≤ upperGap)
  rintro ⟨hlo,hhi⟩
  have tooHigh (yes : List ℕ) (known : ∀ p ∈ yes, p ∈ X) (nd : yes.Nodup)
      (gt : upperGap < listRatio yes) : False := by
    rw [← ratio_list nd] at gt
    exact (not_lt_of_ge ((ratio_mono (show yes.toFinset ⊆ X from
      fun p hp => known p (List.mem_toFinset.mp hp))).trans hhi)) gt
  have tooLow (no available : List ℕ) (absent : ∀ p ∈ no, p ∉ X)
      (tab : candidates.toFinset \ no.toFinset = available.toFinset) (nd : available.Nodup)
      (lt : listRatio available < lowerGap) : False := by
    rw [← ratio_list nd, ← tab] at lt
    exact (not_lt_of_ge (hlo.trans (ratio_mono (show X ⊆ candidates.toFinset \ no.toFinset from
      fun p hp => Finset.mem_sdiff.mpr ⟨sub hp,fun h => absent p (List.mem_toFinset.mp h) hp⟩)))) lt
  by_cases m63463 : 63463 ∈ X
  · by_cases m131071 : 131071 ∈ X
    · exact tooHigh [63463,131071] (by simp [m63463, m131071]) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,upperGap])
    · by_cases m155383 : 155383 ∈ X
      · exact tooHigh [63463,155383] (by simp [m63463, m155383]) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,upperGap])
      · by_cases m262147 : 262147 ∈ X
        · by_cases m524287 : 524287 ∈ X
          · exact tooHigh [63463,262147,524287] (by simp [m63463, m262147, m524287]) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,upperGap])
          · have m1015423 : 1015423 ∉ X := clash (r:=7933) m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573 ∉ X := requiresChild m524287 (by decide) (by norm_num) (by decide) (by decide) (by decide)
            have m4194271 : 4194271 ∉ X := requiresChild m131071 (by decide) (by norm_num) (by decide) (by decide) (by decide)
            exact tooLow [131071,155383,524287,1015423,1048573,4194271] [63463,262147,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m131071, m155383, m524287, m1015423, m1048573, m4194271]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
        · by_cases m524287 : 524287 ∈ X
          · have m1015423 : 1015423 ∉ X := clash (r:=7933) m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
            exact tooLow [131071,155383,262147,1015423] [63463,524287,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m131071, m155383, m262147, m1015423]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
          · exact tooLow [131071,155383,262147,524287] [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m131071, m155383, m262147, m524287]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
  · by_cases m131071 : 131071 ∈ X
    · by_cases m155383 : 155383 ∈ X
      · by_cases m262147 : 262147 ∈ X
        · by_cases m524287 : 524287 ∈ X
          · by_cases m1015423 : 1015423 ∈ X
            · exact tooHigh [131071,155383,262147,524287,1015423] (by simp [m131071, m155383, m262147, m524287, m1015423]) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,upperGap])
            · by_cases m1048573 : 1048573 ∈ X
              · exact tooHigh [131071,155383,262147,524287,1048573] (by simp [m131071, m155383, m262147, m524287, m1048573]) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,upperGap])
              · by_cases m4194271 : 4194271 ∈ X
                · have m8123383 : 8123383 ∉ X := requiresChild m1015423 (by decide) (by norm_num) (by decide) (by decide) (by decide)
                  have m8662657 : 8662657 ∉ X := clash (r:=19423) m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183 ∈ X
                  · have m17325313 : 17325313 ∉ X := requiresChild m8662657 (by decide) (by norm_num) (by decide) (by decide) (by decide)
                    by_cases m33554167 : 33554167 ∈ X
                    · have m67108351 : 67108351 ∉ X := clash (r:=131071) m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223 ∈ X
                      · have m116917561 : 116917561 ∉ X := clash (r:=223) m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
                        exact tooLow [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] [131071,155383,262147,524287,4194271,16777183,33554167,116916223,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351, m116917561]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
                      · exact tooLow [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] [131071,155383,262147,524287,4194271,16777183,33554167,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m67108351, m116916223]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
                    · exact tooLow [63463,1015423,1048573,8123383,8662657,17325313,33554167] [131071,155383,262147,524287,4194271,16777183,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m17325313, m33554167]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
                  · have m17325313 : 17325313 ∉ X := requiresChild m8662657 (by decide) (by norm_num) (by decide) (by decide) (by decide)
                    exact tooLow [63463,1015423,1048573,8123383,8662657,16777183,17325313] [131071,155383,262147,524287,4194271,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m8123383, m8662657, m16777183, m17325313]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
                · have m8123383 : 8123383 ∉ X := requiresChild m1015423 (by decide) (by norm_num) (by decide) (by decide) (by decide)
                  exact tooLow [63463,1015423,1048573,4194271,8123383] [131071,155383,262147,524287,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m1015423, m1048573, m4194271, m8123383]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
          · by_cases m1015423 : 1015423 ∈ X
            · have m1048573 : 1048573 ∉ X := requiresChild m524287 (by decide) (by norm_num) (by decide) (by decide) (by decide)
              exact tooLow [63463,524287,1048573] [131071,155383,262147,1015423,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m524287, m1048573]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
            · exact tooLow [63463,524287,1015423] [131071,155383,262147,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m524287, m1015423]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
        · exact tooLow [63463,262147] [131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m262147]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
      · exact tooLow [63463,155383] [131071,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m155383]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])
    · exact tooLow [63463,131071] [155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] (by simp [m63463, m131071]) (by decide) (by decide) (by norm_num [listRatioCons,listRatioNil,weight,lowerGap])

theorem small_from_mass (T : Finset ℕ)
    (mass : (1:ℚ)/1000000000 < ∑ p ∈ T, 1/(p:ℚ)) :
    ∃ r ∈ T, r < 1000000000*T.card := by
  have nonempty : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at mass
    norm_num at mass
  have ck : (0:ℚ) < T.card := by exact_mod_cast Finset.card_pos.mpr nonempty
  by_contra! noneSmall
  have per (p : ℕ) (hp : p∈T) : 1/(p:ℚ) ≤ 1/(1000000000*(T.card:ℚ)) := by
    apply one_div_le_one_div_of_le (mul_pos (by norm_num) ck)
    exact_mod_cast noneSmall p hp
  have upper := Finset.sum_le_sum per
  simp only [Finset.sum_const,nsmul_eq_mul] at upper
  have eq : (T.card:ℚ)*(1/(1000000000*(T.card:ℚ))) = 1/1000000000 := by
    field_simp [ck.ne']
  linarith

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4500 in
theorem repeatedMassAwayFrom65537 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hcore : ∀ t ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), t ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (gap : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q^2 ∣ n → q < 49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423) :
    (1:ℚ)/1000000000 < ∑ q ∈ S.erase 65537, 1/(q:ℚ) := by
  classical
  by_contra! mass
  let E := S.erase 65537
  have eData (r : ℕ) (hr : r ∈ E) : r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n :=
    (hS r).mp (Finset.mem_erase.mp hr).2
  have et : 2 ∉ E := fun h => (eData 2 h).2.1 rfl
  have ez : 65537 ∉ E := Finset.notMem_erase _ _
  have huge (r : ℕ) (hr : r ∈ E) : 1000000000 < r := by
    have sq := (eData r hr).1
    have pos : (0:ℚ)<r := by exact_mod_cast sq.pos
    have h : 1/(r:ℚ) ≤ ∑ t ∈ E, 1/(t:ℚ) :=
      Finset.single_le_sum (f:=fun t : ℕ => 1/(t:ℚ)) (fun t _ => div_nonneg zero_le_one (Nat.cast_nonneg t)) hr
    have u := (div_le_div_iff₀ pos (by norm_num : (0:ℚ)<1000000000)).mp (h.trans mass)
    have lo : 1000000000 ≤ r := by exact_mod_cast (by linarith : (1000000000:ℚ) ≤ r)
    have ne : r ≠ 1000000000 := by rintro rfl; norm_num at sq
    omega

  let wt (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  let charge (p : ℕ) : ℚ := 2/((p:ℚ)+1)

  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let slots : List ℕ := [223,7933,19423]
  let candidates : List ℕ :=
    [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,
     16777183,17325313,33554167,67108351,116916223,116917561,277205023,
     536866807,554410111,636452863]
  let bases : List ℕ := slots ++ 65537 :: candidates
  let testDivisors : List ℕ :=
    [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,
     229,233,373,839,991,2017,2693,3079]

  let Branch (n : ℕ) : Prop :=
    Erdos1052.IsUnitaryPerfect n ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 65537 → q ≤ 1000000000 → ¬q^2 ∣ n) ∧
    (∀ t ∈ core, t ∣ n) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → ¬q^2 ∣ n → q < 49468 → q ∈ core)

  let Simple (n q : ℕ) : Prop := q.Prime ∧ q ≠ 2 ∧ (q ≠ 65537 ∧ ¬q^2 ∣ n) ∧ q ∣ n

  have coreData : ∀ t ∈ core, t.Prime ∧ t ≠ 2 ∧ t ≠ 65537 ∧ t ≤ 19423 := by
    intro t ht
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with h|h|h|h|h|h|h|h|h|h <;> subst t <;> norm_num

  have coreSimple {n t : ℕ} (b : Branch n) (ht : t ∈ core) : Simple n t :=
    by
    obtain ⟨pr,odd,ne,small⟩ := coreData t ht
    exact ⟨pr,odd,⟨ne,b.2.1 t pr odd ne (by clear * - small; omega)⟩,b.2.2.1 t ht⟩

  have simpleExponent {n q : ℕ} (b : Branch n) (h : Simple n q) : n.factorization q = 1 := by
    obtain ⟨hq,_,⟨_,sq⟩,hd⟩ := h
    have hn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect b.1).1.ne'
    have lo := hq.factorization_pos_of_dvd hn hd
    have hi := mt (hq.pow_dvd_iff_le_factorization hn).mpr sq
    omega

  have oddCoprime {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : q.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm)).symm

  have successor {n p d : ℕ} (b : Branch n) (hp : Simple n p)
      (hc : d.Coprime 2) (hd : d ∣ p+1) : d ∣ n :=
    component_divisor b.1 hp.1 hp.2.2.2 hc (by simpa [simpleExponent b hp] using hd)

  have uniqueConsumer {n r p q : ℕ} (b : Branch n) (hr : r.Prime)
      (h2 : r ≠ 2) (sq : ¬r^2 ∣ n) (hp : Simple n p) (hq : Simple n q)
      (dp : r ∣ p+1) (dq : r ∣ q+1) : p = q := by
    by_contra ne
    have no := no_second_source b.1 hp.1 hp.2.2.2 ne hq.1 hq.2.2.2
      hq.2.2.1.2 ((oddCoprime hr h2).pow_left 2)
      (by rwa [add_comm]) sq (d:=1) (by simpa only [pow_one] using dp)
    exact no (by simp [simpleExponent b hp])

  /- The primes outside the core are 1 modulo 3 because 5 already supplies 3. -/
  have residue {n p : ℕ} (b : Branch n) (hp : Simple n p) (lo : 49467 < p) : p % 3 = 1 := by
    have hnd : ¬ 3 ∣ p := by
      intro hd
      have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.1).mp hd
      omega
    have hnd' : ¬ 3 ∣ p+1 := by
      intro hd
      have h := uniqueConsumer b Nat.prime_three (by decide) (b.2.1 3 Nat.prime_three (by decide) (by decide) (by decide)) hp
        (coreSimple b (show 5 ∈ core by decide)) hd (by decide)
      omega
    omega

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

  let oddProducts : List ℕ :=
    [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,
     8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,
     65537,19423,7933,154082659,223,233831779,226439329,116916001,58458781,
     34650409,29228833,14152249,14614751,4331329,1769059]

  have productTable : subsetProducts 500000000 bases = oddProducts := by
    have h0 : subsetProducts 500000000 [] = [1] := rfl
    have h1 : subsetProducts 500000000 [636452863] = [1] := by
      rw [subCons,h0]
      decide
    have h2 : subsetProducts 500000000 [554410111,636452863] = [1] := by
      rw [subCons,h1]
      decide
    have h3 : subsetProducts 500000000 [536866807,554410111,636452863] = [1] := by
      rw [subCons,h2]
      decide
    have h4 : subsetProducts 500000000 [277205023,536866807,554410111,636452863] = [1,277205023] := by
      rw [subCons,h3]
      decide
    have h5 : subsetProducts 500000000 [116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561] := by
      rw [subCons,h4]
      decide
    have h6 : subsetProducts 500000000 [116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223] := by
      rw [subCons,h5]
      decide
    have h7 : subsetProducts 500000000 [67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351] := by
      rw [subCons,h6]
      decide
    have h8 : subsetProducts 500000000 [33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167] := by
      rw [subCons,h7]
      decide
    have h9 : subsetProducts 500000000 [17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313] := by
      rw [subCons,h8]
      decide
    have h10 : subsetProducts 500000000 [16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183] := by
      rw [subCons,h9]
      decide
    have h11 : subsetProducts 500000000 [8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657] := by
      rw [subCons,h10]
      decide
    have h12 : subsetProducts 500000000 [8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383] := by
      rw [subCons,h11]
      decide
    have h13 : subsetProducts 500000000 [4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271] := by
      rw [subCons,h12]
      decide
    have h14 : subsetProducts 500000000 [1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573] := by
      rw [subCons,h13]
      decide
    have h15 : subsetProducts 500000000 [1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423] := by
      rw [subCons,h14]
      decide
    have h16 : subsetProducts 500000000 [524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287] := by
      rw [subCons,h15]
      decide
    have h17 : subsetProducts 500000000 [262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147] := by
      rw [subCons,h16]
      decide
    have h18 : subsetProducts 500000000 [155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383] := by
      rw [subCons,h17]
      decide
    have h19 : subsetProducts 500000000 [131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071] := by
      rw [subCons,h18]
      decide
    have h20 : subsetProducts 500000000 [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463] := by
      rw [subCons,h19]
      decide
    have h21 : subsetProducts 500000000 [65537,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,65537] := by
      rw [subCons,h20]
      decide
    have h22 : subsetProducts 500000000 [19423,65537,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,65537,19423] := by
      rw [subCons,h21]
      decide
    have h23 : subsetProducts 500000000 [7933,19423,65537,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,65537,19423,7933,154082659] := by
      rw [subCons,h22]
      decide
    have h24 : subsetProducts 500000000 [223,7933,19423,65537,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] = [1,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,63463,65537,19423,7933,154082659,223,233831779,226439329,116916001,58458781,34650409,29228833,14152249,14614751,4331329,1769059] := by
      rw [subCons,h23]
      decide
    exact h24

  let coveredRow (u : ℕ) : Prop := ∀ k ∈ List.range 30,
      let p := 2^k*u-1
      0 < k → 49467 < p → p ≤ 1000000000 → p%3=1 →
      p ∈ candidates ∨ ∃ d ∈ testDivisors, 1<d ∧ d<p ∧ d∣p

  let checkEntry (k u : ℕ) : Bool :=
    let p := 2^k*u-1
    if k = 0 ∨ p ≤ 49467 ∨ 1000000000 < p ∨ p%3 ≠ 1 then true
    else if p ∈ candidates then true
    else testDivisors.any fun d => decide (1 < d ∧ d < p ∧ p % d = 0)

  let checkRow (u : ℕ) : Bool := (List.range 30).all fun k => checkEntry k u

  have rowSound {u : ℕ} (ok : checkRow u = true) : coveredRow u := by
    intro k hk
    dsimp only
    intro pos lo hi mod
    have val : checkEntry k u = true := List.all_eq_true.mp ok k hk
    unfold checkEntry at val
    dsimp only at val
    rw [if_neg (by omega)] at val
    by_cases mem : 2^k*u-1 ∈ candidates
    · exact Or.inl mem
    · rw [if_neg mem] at val
      obtain ⟨d,hd,h⟩ := List.any_eq_true.mp val
      have h' := of_decide_eq_true h
      exact Or.inr ⟨d,hd,h'.1,h'.2.1,Nat.dvd_of_mod_eq_zero h'.2.2⟩

  have coverTable : ∀ u ∈ oddProducts, coveredRow u := by
    intro u hu
    apply rowSound
    simp only [oddProducts,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide

  have spent : ∀ r ∈ core, r ∉ slots → ∃ t ∈ core, r ∣ t+1 := by
    intro r hr free
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h <;> subst r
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

  /- Every additional simple prime through one billion is one of twenty explicit primes. -/
  have supportBound {n : ℕ} (b : Branch n) (p : ℕ) (hp : Simple n p) (cap : p ≤ 1000000000) :
      p ∈ core ∨ p ∈ candidates := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases small : p < 49468
      · exact Or.inl (b.2.2.2 p hp.1 hp.2.1 hp.2.2.2 hp.2.2.1.2 small)
      right
      let u := (p+1)/2
      let k := u.factorization 2
      let m := u / 2^k
      have hop := hp.1.eq_two_or_odd.resolve_left hp.2.1
      have hu : 2*u = p+1 := by dsimp [u]; omega
      have hu0 : 0 < u := by omega
      have hfac : 2^k*m = u := Nat.ordProj_mul_ordCompl_eq_self u 2
      have hm2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hu0.ne'
      have hmu : m ∣ u := Nat.ordCompl_dvd u 2
      have hm0 : 0 < m := by
        apply Nat.pos_of_ne_zero
        intro h0
        rw [h0,mul_zero] at hfac
        exact hu0.ne' hfac.symm
      have hmle := Nat.le_of_dvd hu0 hmu
      have hshift : m ∣ p+1 := hmu.trans (hu ▸ dvd_mul_left u 2)
      have hsq : Squarefree m := by
        apply Nat.squarefree_iff_prime_squarefree.mpr
        intro r hr hd
        have h2 : r ≠ 2 := fun he => hm2 (he ▸ ((dvd_mul_right r r).trans hd))
        by_cases hz : r = 65537
        · subst r
          have hl := Nat.le_of_dvd hm0 hd
          norm_num at hl
          clear * - hl cap hu hmle
          omega
        have hrm := (dvd_mul_right r r).trans hd
        have hl := Nat.le_of_dvd hm0 hrm
        exact b.2.1 r hr h2 hz (by clear * - hl hmle hu cap; omega) (successor b hp ((oddCoprime hr h2).pow_left 2)
          (by simpa [pow_two] using hd.trans hshift))
      have allow (r : ℕ) (hrm : r ∈ m.primeFactors) : r ∈ bases := by
        obtain ⟨hr,hd,-⟩ := Nat.mem_primeFactors.mp hrm
        have h2 : r ≠ 2 := fun he => hm2 (he ▸ hd)
        have rshift := hd.trans hshift
        by_cases hz : r=65537
        · simp [bases,hz]
        have hl := Nat.le_of_dvd hm0 hd
        have rsq := b.2.1 r hr h2 hz (by clear * - hl hmle hu cap; omega)
        have hrn : Simple n r := ⟨hr,h2,⟨hz,rsq⟩,successor b hp (oddCoprime hr h2) rshift⟩
        rcases ih r (by clear * - hu hmle hl small; omega) hrn (by clear * - hu hmle hl cap; omega) with hc|hc
        · have openSlot : r ∈ slots := by
            by_contra h
            obtain ⟨t,ht,hrt⟩ := spent r hc h
            have eq := uniqueConsumer b hr h2 rsq hp (coreSimple b ht) rshift hrt
            have smallt := (coreData t ht).2.2.2
            clear * - eq small smallt
            omega
          exact List.mem_append_left _ openSlot
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)
      have eq := Nat.prod_primeFactors_of_squarefree hsq
      have bound : ∏ r ∈ m.primeFactors, r ≤ 500000000 := by rw [eq]; clear * - hu cap hmle; omega
      have memProd := product_mem (L:=bases) allow (fun r hr => (Nat.mem_primeFactors.mp hr).1.pos) bound
      rw [productTable,eq] at memProd
      have hm : m ∈ oddProducts := memProd
      have hk : k+1 < 30 := by
        by_contra! hl
        have he : (2:ℕ)^29 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
        have hpu := Nat.le_of_dvd hu0 (show 2^k ∣ u from ⟨m,hfac.symm⟩)
        norm_num at he
        clear * - hu cap he hpu
        omega
      have form : 2^(k+1)*m-1 = p := by rw [pow_succ',mul_assoc,hfac,hu]; omega
      have tab := coverTable m hm (k+1) (List.mem_range.mpr hk)
      dsimp only at tab
      rw [form] at tab
      rcases tab (by omega) (by omega) cap (residue b hp (by omega)) with hc|⟨d,_,hd1,hdp,hd⟩
      · exact hc
      · rcases (Nat.dvd_prime hp.1).mp hd with h|h <;> omega

  let weight (p : ℕ) : ℚ := 1+1/(p:ℚ)
  let ratio (X : Finset ℕ) : ℚ := ∏ p ∈ X, weight p
  have ratioDef (X : Finset ℕ) : ratio X = ∏ p ∈ X, weight p := rfl

  let upperGap : ℚ := 34360432957/34359738368
  let lowerGap : ℚ := 50001007/50000000

  have weight_ge_one (p : ℕ) : 1 ≤ weight p := by
    unfold weight
    have h : 0 ≤ 1/(p:ℚ) := by positivity
    linarith

  have ratio_mono {X Y : Finset ℕ} (h : X ⊆ Y) : ratio X ≤ ratio Y :=
    Finset.prod_le_prod_of_subset_of_one_le h (fun i _ => le_trans zero_le_one (weight_ge_one i))
      (fun i _ _ => weight_ge_one i)

  /- The admissible subsets cannot meet the interval forced by a small tail.
  Each numerical leaf compares a product of exact rational numbers. -/
  have candidateData : ∀ p ∈ candidates, 49467 < p ∧ p ≤ 1000000000 ∧ p ≠ 65537 := by
    intro p hp
    simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> decide

  have finiteGap {n : ℕ} (b : Branch n) (X : Finset ℕ)
      (sub : X ⊆ candidates.toFinset) (real : ∀ p ∈ X, Simple n p)
      (completeX : ∀ p ∈ candidates, Simple n p → p ∈ X) :
      ¬ (lowerGap ≤ ratio X ∧ ratio X ≤ upperGap) := by
    rintro ⟨hlo,hhi⟩
    have clash {p q r : ℕ} (hp : p ∈ X) (hne : p ≠ q) (hr : r.Prime)
        (h2 : r ≠ 2) (hz : r ≠ 65537) (dp : r ∣ p+1) (dq : r ∣ q+1) : q ∉ X := by
      intro hq
      have cap := (candidateData p (List.mem_toFinset.mp (sub hp))).2.1
      have ps := real p hp
      have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hr h2 ps.1 ps.2.1 dp
      exact hne (uniqueConsumer b hr h2 (b.2.1 r hr h2 hz (by clear * - le cap; omega)) ps (real q hq) dp dq)
    have requiresChild {p r : ℕ} (no : r ∉ X) (rs : r ∈ candidates) (hr : r.Prime)
        (h2 : r ≠ 2) (hz : r ≠ 65537) (dr : r ∣ p+1) : p ∉ X :=
      fun hp => no (completeX r rs ⟨hr,h2,⟨hz,b.2.1 r hr h2 hz (candidateData r rs).2.1⟩,successor b (real p hp) (oddCoprime hr h2) dr⟩)
    exact (numericalExclusion X sub clash requiresChild) ⟨hlo,hhi⟩

  let large (n : ℕ) := n.primeFactors.filter (fun p => 1000000000 < p ∧ ¬p^2 ∣ n)
  let pool := (core ++ candidates).toFinset

  have largeData {n p : ℕ} (hp : p ∈ large n) : Simple n p ∧ 1000000000 < p := by
    obtain ⟨hmem,hbig,hsq⟩ := Finset.mem_filter.mp hp
    change 1000000000 < p at hbig
    obtain ⟨hprime,hd,-⟩ := Nat.mem_primeFactors.mp hmem
    exact ⟨⟨hprime,by omega,⟨by omega,hsq⟩,hd⟩,hbig⟩

  have hpos {n : ℕ} (b : Branch n) : 0 < n :=
    (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect b.1).1

  have memLarge {n p : ℕ} (b : Branch n) (hp : Simple n p) (big : 1000000000 < p) :
      p ∈ large n := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp.1,hp.2.2.2,(hpos b).ne'⟩,big,hp.2.2.1.2⟩

  let HasChild (n : ℕ) (S : Finset ℕ) (p : ℕ) : Prop := ∃ r ∈ S, Simple n r ∧ r ∣ p+1

  let childPick (n : ℕ) (S : Finset ℕ) (p : ℕ) : ℕ := by
    classical
    exact if h : HasChild n S p then h.choose else 0

  have childSpec {n p : ℕ} {S : Finset ℕ} (h : HasChild n S p) :
      childPick n S p ∈ S ∧ Simple n (childPick n S p) ∧ childPick n S p ∣ p+1 := by
    classical
    unfold childPick
    rw [dif_pos h]
    exact h.choose_spec

  have sameChild {n p q : ℕ} {S : Finset ℕ} (b : Branch n) (hp : Simple n p) (hq : Simple n q)
      (cs : HasChild n S p) (ct : HasChild n S q) (eq : childPick n S p = childPick n S q) : p=q := by
    obtain ⟨_,hr,hd⟩ := childSpec cs
    apply uniqueConsumer b hr.1 hr.2.1 hr.2.2.1.2 hp hq hd
    rw [eq]
    exact (childSpec ct).2.2

  have pureShape {n p : ℕ} (b : Branch n) (hp : Simple n p)
      (no : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 65537 → ¬r ∣ p+1) :
      ∃ i j : ℕ, 1 ≤ i ∧ p+1=2^i*65537^j := by
    let u := (p+1)/2
    let k := u.factorization 2
    let m := u / 2^k
    have hop := hp.1.eq_two_or_odd.resolve_left hp.2.1
    have hu : 2*u=p+1 := by dsimp [u]; omega
    have hu0 : 0 < u := by omega
    have fac : 2^k*m=u := Nat.ordProj_mul_ordCompl_eq_self u 2
    have hm2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hu0.ne'
    have mpos : m ≠ 0 := by
      intro hm
      rw [hm,mul_zero] at fac
      exact hu0.ne' fac.symm
    have hshift : m ∣ p+1 := (Nat.ordCompl_dvd u 2).trans (hu ▸ dvd_mul_left u 2)
    have primePower : m = 65537 ^ m.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd mpos
      intro r hr hd
      by_contra hz
      have h2 : r≠2 := fun e => hm2 (e ▸ hd)
      have hs := hd.trans hshift
      exact no r hr h2 hz hs
    refine ⟨k+1, m.primeFactorsList.length, by omega, ?_⟩
    calc
      p+1 = 2^(k+1)*m := by rw [pow_succ',mul_assoc,fac,hu]
      _ = _ := congrArg (fun x => 2^(k+1)*x) primePower

  /- The full product over all the large simple factors is at most the
  reciprocal of 1 - 73.5/10^9. This bound is uniform in the exponents and in n. -/
  have tailBound (b : Branch n) :
      ratio (large n) * (1-735/10000000000) ≤ 1 := by
    classical
    let P := large n
    let I := P.filter (HasChild n P)
    let L := P \ I
    let K := L.filter (HasChild n pool)
    let H := L \ K
    have sI : I ⊆ P := Finset.filter_subset _ _
    have sL : L ⊆ P := Finset.sdiff_subset
    have sK : K ⊆ L := Finset.filter_subset _ _
    have sH : H ⊆ L := Finset.sdiff_subset
    have big (p : ℕ) (hp : p ∈ P) := (largeData hp).2
    have real (p : ℕ) (hp : p ∈ P) := (largeData hp).1
    have ic (p : ℕ) (hp : p ∈ I) : HasChild n P p := (Finset.mem_filter.mp hp).2
    have kc (p : ℕ) (hp : p ∈ K) : HasChild n pool p := (Finset.mem_filter.mp hp).2
    have smallCard : K.card ≤ 30 := by
      have : pool.card = 30 := by decide
      rw [← this]
      exact Finset.card_le_card_of_injOn (childPick n pool) (fun p hp => (childSpec (kc p hp)).1)
        (fun p hp q hq eq => sameChild b (real p (sL (sK hp))) (real q (sL (sK hq))) (kc p hp) (kc q hq) eq)
    have kcBound : ∑ p ∈ K, charge p ≤ 60/1000000000 := by
      have per (p : ℕ) (hp : p ∈ K) : charge p ≤ 2/1000000000 := by
        have hb : (1000000000:ℚ) < p := by exact_mod_cast big p (sL (sK hp))
        unfold charge
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
        linarith
      calc
        _ ≤ ∑ _p ∈ K, (2/1000000000:ℚ) := Finset.sum_le_sum per
        _ = (K.card:ℚ)*(2/1000000000) := by simp
        _ ≤ _ := by have hh : (K.card:ℚ) ≤ 30 := by exact_mod_cast smallCard
                    linarith
    have noSimple (p : ℕ) (hp : p ∈ H) (r : ℕ) (hr : Simple n r) (hd : r ∣ p+1) : False := by
      obtain ⟨hpL,hpK⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpP,hpI⟩ := Finset.mem_sdiff.mp hpL

      by_cases high : 1000000000 < r
      · exact hpI (Finset.mem_filter.mpr ⟨hpP,r,memLarge b hr high,hr,hd⟩)
      have cover := supportBound b r hr (Nat.le_of_not_gt high)
      have inpool : r ∈ pool := List.mem_toFinset.mpr (List.mem_append.mpr cover)
      exact hpK (Finset.mem_filter.mpr ⟨hpL,r,inpool,hr,hd⟩)
    let J := H.filter (fun p => ∃ t ∈ E, t ∣ p+1)
    let G := H.filter (fun p => ¬ ∃ t ∈ E, t ∣ p+1)
    have allowed (p : ℕ) (hp : p ∈ H) (r : ℕ) (hr : r.Prime) (hd : r ∣ p+1) :
        r ∈ insert 2 (insert 65537 E) := by
      by_cases h2 : r=2
      · exact Finset.mem_insert.mpr (Or.inl h2)
      by_cases hz : r=65537
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hz))
      have rn := successor b (real p (sL (sH hp))) (oddCoprime hr h2) hd
      have sq : r^2 ∣ n := by
        by_contra neg
        exact noSimple p hp r ⟨hr,h2,⟨hz,neg⟩,rn⟩ hd
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz,(hS r).mpr ⟨hr,h2,sq⟩⟩))
    have jc := additionalCharge J E (fun t ht => (eData t ht).1) et ez mass
      (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => allowed p (Finset.mem_filter.mp hp).1)
    have gc := pureCharge G (fun p hp => big p (sL (sH (Finset.mem_filter.mp hp).1))) (by
      intro p hp
      obtain ⟨hpH,hpJ⟩ := Finset.mem_filter.mp hp
      apply pureShape b (real p (sL (sH hpH)))
      intro r hr h2 hz hd
      have hh := allowed p hpH r hr hd
      have he := (Finset.mem_insert.mp ((Finset.mem_insert.mp hh).resolve_left h2)).resolve_left hz
      exact hpJ ⟨r,he,hd⟩)
    have split : (∑p∈J,charge p)+(∑p∈G,charge p)=∑p∈H,charge p :=
      Finset.sum_filter_add_sum_filter_not H _ charge
    change (∑p∈J,charge p) ≤ _ at jc
    change (∑p∈G,charge p) ≤ _ at gc
    have tot : ∑ p ∈ L, charge p ≤ 735/10000000000 := by
      have eq : (∑p∈H,charge p)+(∑p∈K,charge p)=∑p∈L,charge p := Finset.sum_sdiff sK
      linarith
    have f := forestLeafBound P I sI (childPick n P) (fun p hp => (real p hp).1.two_le)
      (fun p hp => (childSpec (ic p hp)).1)
      (fun p hp q hq eq => sameChild b (real p (sI hp)) (real q (sI hq)) (ic p hp) (ic q hq) eq)
      (fun p hp =>
        let h := childSpec (ic p hp)
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le h.2.1.1 h.2.1.2.1
          (real p (sI hp)).1 (real p (sI hp)).2.1 h.2.2) tot (by norm_num)
    have weights : ratio P = ∏ p ∈ P, wt p := by
      apply Finset.prod_congr rfl
      intro p hp
      have h : (p:ℚ) ≠ 0 := by exact_mod_cast (real p hp).1.ne_zero
      unfold weight wt
      field_simp
    change ratio P * _ ≤ _
    rw [weights]
    exact f

  let component (n p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p

  have unitBalance {n : ℕ} (b : Branch n) : ∏ p ∈ n.primeFactors, component n p = 2 := by
    have hn : (n:ℚ) ≠ 0 := by exact_mod_cast (hpos b).ne'
    have num : ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p) = 2*n := by
      exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul b.1
    have den : ∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p = n := by
      exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self (hpos b).ne'
    calc
      _ = ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
        unfold component
        field_simp
        ring
      _ = _ := by rw [Finset.prod_div_distrib,num,den]; field_simp

  have coreRatio : ratio core.toFinset = 68719476736/34360432957 := coreRatioValue

  have compMonotone {n p : ℕ} {e : ℕ} (hp : 2 ≤ p) (he : e ≤ n.factorization p) :
      component n p ≤ 1 + 1/(p:ℚ)^e := by
    have oneP : (1:ℚ) ≤ p := by exact_mod_cast (by omega : 1≤p)
    have pos : (0:ℚ)<p := by linarith
    apply add_le_add (le_refl (1:ℚ))
    exact one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ oneP he)

  /- The exact divisor sum contradicts the assumed small reciprocal mass. -/
  have noSmallMass (b : Branch n) (ha : 48 ≤ n.factorization 2) : False := by
    classical
    let X := candidates.toFinset.filter (· ∈ n.primeFactors)
    let C := core.toFinset
    let P := large n
    have modX (p : ℕ) (hp : p ∈ X) := candidateData p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
    have realX (p : ℕ) (hp : p ∈ X) : Simple n p := by
      obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).2
      obtain ⟨lo,_,ne⟩ := modX p hp
      exact ⟨hq,by omega,⟨ne,b.2.1 p hq (by omega) ne (modX p hp).2.1⟩,hd⟩
    have allX (p : ℕ) (hp : p ∈ candidates) (h : Simple n p) : p ∈ X :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp,Nat.mem_primeFactors.mpr ⟨h.1,h.2.2.2,(hpos b).ne'⟩⟩
    have dXP : Disjoint X P := Finset.disjoint_left.mpr (fun p hx hP =>
      (Nat.not_lt_of_ge (modX p hx).2.1) (largeData hP).2)
    have dC : Disjoint C (X∪P) := by
      apply Finset.disjoint_left.mpr
      intro p hc hxp
      have h := (coreData p (List.mem_toFinset.mp hc)).2.2.2
      rcases Finset.mem_union.mp hxp with hx|hP
      · have := (modX p hx).1; omega
      · have := (largeData hP).2; omega
    have justSimple {p : ℕ} (hp : p ∈ C ∪ (X ∪ P)) : Simple n p := by
      rcases Finset.mem_union.mp hp with h|h
      · exact coreSimple b (List.mem_toFinset.mp h)
      rcases Finset.mem_union.mp h with h|h
      · exact realX p h
      · exact (largeData h).1
    have zprime : Nat.Prime 65537 := by norm_num
    have tmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by clear * - ha; omega : n.factorization 2 ≠ 0),(hpos b).ne'⟩
    have sEq : n.primeFactors.erase 65537 = insert 2 (E ∪ (C ∪ (X ∪ P))) := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h65537, hp⟩
        by_cases h2 : p = 2
        · exact Or.inl h2
        right
        obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hp
        by_cases sq : p^2 ∣ n
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h65537,(hS p).mpr ⟨hq,h2,sq⟩⟩)
        apply Finset.mem_union_right
        have ordinary : Simple n p := ⟨hq,h2,⟨h65537,sq⟩,hd⟩
        by_cases high : 1000000000 < p
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (memLarge b ordinary high))
        rcases supportBound b p ordinary (Nat.le_of_not_gt high) with hc|hx
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hc)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (allX p hx ordinary))
      · rintro (rfl|h)
        · exact ⟨by decide,tmem⟩
        rcases Finset.mem_union.mp h with he|h
        · have v := eData p he
          exact ⟨(Finset.mem_erase.mp he).1,Nat.mem_primeFactors.mpr
            ⟨v.1,(dvd_pow_self p (by decide : 2 ≠ 0)).trans v.2.2,(hpos b).ne'⟩⟩
        have v := justSimple h
        exact ⟨v.2.2.1.1, Nat.mem_primeFactors.mpr ⟨v.1,v.2.2.2,(hpos b).ne'⟩⟩
    have tnew : 2 ∉ E ∪ (C ∪ (X ∪ P)) := fun h =>
      (justSimple ((Finset.mem_union.mp h).resolve_left et)).2.1 rfl
    have dE : Disjoint E (C ∪ (X ∪ P)) :=
      Finset.disjoint_left.mpr (fun p he hp => (justSimple hp).2.2.1.2 (eData p he).2.2)
    have eqR (F : Finset ℕ) (h : ∀ p ∈ F, Simple n p) : ∏p∈F,component n p = ratio F := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [component,weight,simpleExponent b (h p hp)]
    let fermatWeight : ℚ := if 65537 ∈ n.primeFactors then component n 65537 else 1
    have bal : fermatWeight * (∏ p ∈ n.primeFactors.erase 65537, component n p) = 2 := by
      by_cases hm : 65537 ∈ n.primeFactors
      · rw [show fermatWeight = component n 65537 by simp [fermatWeight,hm],
          Finset.mul_prod_erase _ _ hm]
        exact unitBalance b
      · simpa [fermatWeight, hm, Finset.erase_eq_of_notMem hm] using unitBalance b
    rw [sEq,Finset.prod_insert tnew,Finset.prod_union dE,Finset.prod_union dC,
      Finset.prod_union dXP,eqR C (fun _ hc => coreSimple b (List.mem_toFinset.mp hc)),
      eqR X realX,eqR P (fun _ hp => (largeData hp).1),coreRatio] at bal
    let R := ∏ p ∈ E, component n p
    have exactGap : component n 2*fermatWeight*ratio X*ratio P*R = upperGap := by
      unfold upperGap R
      linear_combination (34360432957/68719476736:ℚ)*bal
    have ratioOne (F : Finset ℕ) : 1 ≤ ratio F := by
      have mono := ratio_mono (Finset.empty_subset F)
      simpa [ratio] using mono
    have cpOne (p : ℕ) : 1 ≤ component n p := by
      unfold component
      exact le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg p) _))
    have fOne : 1 ≤ fermatWeight := by
      dsimp [fermatWeight]
      split
      · exact cpOne 65537
      · rfl
    have rOne : 1 ≤ R := by
      have single := Finset.prod_le_prod_of_subset_of_one_le (f:=component n) (Finset.empty_subset E)
        (fun p _ => zero_le_one.trans (cpOne p)) (fun p _ _ => cpOne p)
      simpa [R] using single
    have rb : R ≤ 1/(1-1/1000000000) := by
      have per (p : ℕ) (hp : p ∈ E) : component n p ≤ 1+1/(p:ℚ) := by
        have data := eData p hp
        have pow := (data.1.pow_dvd_iff_le_factorization (hpos b).ne').mp data.2.2
        simpa only [pow_one] using compMonotone data.1.two_le (by clear * - pow; omega : 1 ≤ n.factorization p)
      have tot := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18.prod_one_add_le_inv_one_sub E
        (fun p : ℕ => 1/(p:ℚ)) (fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p)) (by change (∑p∈E,1/(p:ℚ)) < 1; exact lt_of_le_of_lt mass (by norm_num))
      exact (Finset.prod_le_prod (fun p _ => zero_le_one.trans (cpOne p)) per).trans
        (tot.trans (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1-1/1000000000) (sub_le_sub_left mass 1)))
    apply finiteGap b X (Finset.filter_subset _ _) realX allX
    constructor
    · by_contra! hsmall
      have ct := compMonotone (p:=2) (by decide) ha
      have cz : fermatWeight ≤ 1+1/(65537:ℚ)^2 := by
        dsimp [fermatWeight]
        split
        next hm =>
          have positive := zprime.factorization_pos_of_dvd (hpos b).ne' (Nat.mem_primeFactors.mp hm).2.1
          have ne : n.factorization 65537 ≠ 1 := by
            intro once
            have nine : 9 ∣ n := component_divisor b.1 zprime (Nat.mem_primeFactors.mp hm).2.1
              (by decide) (by rw [once]; decide)
            exact b.2.1 3 Nat.prime_three (by decide) (by decide) (by decide) nine
          exact compMonotone (p:=65537) (by decide) (by omega)
        next => norm_num
      have tail : ratio P ≤ 1/(1-735/10000000000) := (le_div_iff₀ (by norm_num)).mpr (tailBound b)
      have bad : component n 2 * fermatWeight * ratio X * ratio P * R ≤
          (1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*lowerGap*(1/(1-735/10000000000))*(1/(1-1/1000000000)) := by
        apply mul_le_mul _ rb (zero_le_one.trans rOne) (by norm_num [lowerGap])
        apply mul_le_mul _ tail (zero_le_one.trans (ratioOne P)) (by norm_num [lowerGap])
        apply mul_le_mul _ hsmall.le (zero_le_one.trans (ratioOne X)) (by norm_num)
        exact mul_le_mul ct cz (zero_le_one.trans fOne) (by norm_num)
      rw [exactGap] at bad
      norm_num [lowerGap,upperGap] at bad
    · have le : 1 ≤ component n 2*fermatWeight*ratio P :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (cpOne 2) fOne) (ratioOne P)
      have leR : 1 ≤ component n 2*fermatWeight*ratio P*R := one_le_mul_of_one_le_of_one_le le rOne
      calc
        ratio X = ratio X*1 := by ring
        _ ≤ ratio X*(component n 2*fermatWeight*ratio P*R) :=
          mul_le_mul_of_nonneg_left leR (zero_le_one.trans (ratioOne X))
        _ = upperGap := by rw [←exactGap]; ring

  have hsq (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hne : q ≠ 65537) (bound : q ≤ 1000000000)
      (d : q^2 ∣ n) : False := by
    have hqE : q ∈ E := Finset.mem_erase.mpr ⟨hne,(hS q).mpr ⟨hq,h2,d⟩⟩
    exact Nat.not_lt_of_ge bound (huge q hqE)
  have b : Branch n := ⟨hn,hsq,hcore,by
    intro q hq h2 qn sq le
    simpa only [core,List.mem_cons,List.not_mem_nil,or_false] using (gap q hq qn sq le).resolve_left h2⟩
  exact noSmallMass b (by simpa [Nat.factorization_def _ Nat.prime_two] using ha)

end Window1052

open Window1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18 (one_add_sum_le_prod)

-- Admissibility estimate of @tinhnhatpham (#41268).
theorem sum_inv_le_of_adm {N : Finset ℕ}
    (hadm1 : ∀ z ∈ N, 128 ≤ z ∧ N.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) ≤ 4 / 2097 := by
  have hle : ∏ z ∈ N, (1 + ((N.card : ℚ) + 3) / (z : ℚ)) ≤
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hz1 : (128 : ℚ) ≤ z := by exact_mod_cast (hadm1 z hz).1
    have hzk : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hk0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (N.card : ℚ) := by linarith
    have hzpos : (0 : ℚ) < z := by linarith
    rw [show 1 + ((N.card : ℚ) + 3) / (z : ℚ) = ((z : ℚ) + (N.card : ℚ) + 3) / (z : ℚ) by
      field_simp; ring]
    rw [div_le_div_iff₀ hzpos hden]
    nlinarith
  have h1 := one_add_sum_le_prod N (fun z => ((N.card : ℚ) + 3) / (z : ℚ))
    (fun z _ => by positivity)
  have h2 : ∑ z ∈ N, (((N.card : ℚ) + 3) / (z : ℚ)) =
      ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith

-- Multiplicative-order argument of @zarnab222-dev (#46370).
theorem supplier_residue {p z e t : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (he : 2^t ∣ e) (hd : p ∣ z^e+1) : 2^(t+1) ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := he
  let x := (z : ZMod p)^k
  have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hneg : x^(2^t) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [x, ← pow_mul, Nat.mul_comm] using h0
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) hd2)
  have hne : x^(2^t) ≠ 1 := by
    rw [hneg]
    intro heq
    apply htwo
    linear_combination -heq
  have hone : x^(2^(t+1)) = 1 := by rw [pow_succ, pow_mul, hneg]; norm_num
  have hord : orderOf x = 2^(t+1) := orderOf_eq_prime_pow hne hone
  have hx : x ≠ 0 := by
    intro heq
    rw [heq, zero_pow (by positivity)] at hone
    exact zero_ne_one hone
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hx

theorem boundedRepeatedPrimes {S : Finset ℕ}
    (admissible : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (budget : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (mass : (1 : ℚ) / 1000000000 < ∑ z ∈ S.erase 65537, 1 / (z : ℚ)) :
    S.card ≤ 1907483 ∧
    ∃ p ∈ S, p ≠ 65537 ∧ (∀ z ∈ S, z ≠ 65537 → p ≤ z) ∧
      p < 1000000000 * (S.erase 65537).card ∧ p < 1907483000000000 := by
  classical
  have total : ∑ z ∈ S.erase 65537, 1 / (z : ℚ) ≤ ∑ z ∈ S, 1 / (z : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
  have bound := sum_inv_le_of_adm admissible budget
  have lower := mul_lt_mul_of_pos_left (mass.trans_le total)
    (show (0 : ℚ) < (S.card : ℚ) + 3 by positivity)
  have rat : (S.card : ℚ) < 1907484 := by linarith only [lower, bound]
  have card : S.card ≤ 1907483 := by
    have small : S.card < 1907484 := by exact_mod_cast rat
    omega
  obtain ⟨r, hr, small⟩ := small_from_mass (S.erase 65537) mass
  let T := S.erase 65537
  have hT : T.Nonempty := ⟨r, hr⟩
  let p := T.min' hT
  have hp : p ∈ T := T.min'_mem hT
  have least {z : ℕ} (hz : z ∈ T) : p ≤ z := T.min'_le z hz
  have pc := (least hr).trans_lt small
  have size := Finset.card_le_card (Finset.erase_subset 65537 S)
  exact ⟨card, p, (Finset.mem_erase.mp hp).2, (Finset.mem_erase.mp hp).1,
    fun z hz ne => least (Finset.mem_erase.mpr ⟨ne,hz⟩), pc, by omega⟩

/-- When a repeated prime misses the binary factor, its full power divides the
product over the other odd components. Its own component is coprime to it. -/
theorem oddComponentSupply {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (np : p ≠ 2) (pn : p ∣ n) (two : 2 ∣ n)
    (outside : ¬ p ∣ 2 ^ padicValNat 2 n + 1) :
    p ^ n.factorization p ∣ ∏ q ∈ (n.primeFactors.erase 2).erase p, (1 + q ^ n.factorization q) := by
  have nz := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have pm := Nat.mem_primeFactors.mpr ⟨hp, pn, nz⟩
  have tm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two, nz⟩
  have pe : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨np,pm⟩
  have full : p ^ n.factorization p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right ((hp.pow_dvd_iff_le_factorization nz).mpr le_rfl) 2
  let shift := fun q : ℕ => 1 + q ^ n.factorization q
  change p ^ n.factorization p ∣ ∏ q ∈ n.primeFactors, shift q at full
  rw [← Finset.mul_prod_erase n.primeFactors shift tm, ← Finset.mul_prod_erase _ shift pe] at full
  have binary : p.Coprime (shift 2) := hp.coprime_iff_not_dvd.mpr (by
    simpa [shift, Nat.factorization_def n Nat.prime_two, add_comm] using outside)
  have self : p.Coprime (shift p) := by
    apply hp.coprime_iff_not_dvd.mpr
    have d := dvd_pow_self p (hp.factorization_pos_of_dvd nz pn).ne'
    exact fun h => hp.not_dvd_one ((Nat.dvd_add_left d).mp h)
  exact (self.pow_left _).dvd_of_dvd_mul_left ((binary.pow_left _).dvd_of_dvd_mul_left full)
/-- Take the maxima only after bounding the index. The odd-part estimate may
depend on both of the fixed prime parameters and on the exact index. -/
theorem finiteParameterBound (P C : ℕ) (U : ℕ → ℕ → ℕ → ℕ) (V : ℕ → ℕ → ℕ) :
    ∃ M : ℕ, ∀ p s k u : ℕ, p < P → s < C → (k ≤ 49 ∨ k ≤ V p s) → u ≤ U p s k →
      2^k * u ≤ M := by
  let parameters := (Finset.range P).product (Finset.range C)
  let K := max 49 (parameters.sup (fun pair => V pair.1 pair.2))
  let B := parameters.sup (fun pair => (Finset.range (K+1)).sup (U pair.1 pair.2))
  refine ⟨2^K * B, ?_⟩
  intro p s k u hp hs hk hu
  have mem : (p,s) ∈ parameters := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hp, Finset.mem_range.mpr hs⟩
  have index : k ≤ K := hk.elim (fun low => low.trans (le_max_left _ _))
    (fun high => high.trans ((Finset.le_sup (f:=fun pair : ℕ × ℕ => V pair.1 pair.2) mem).trans
      (le_max_right _ _)))
  have uB : U p s k ≤ B :=
    (Finset.le_sup (f:=U p s) (Finset.mem_range.mpr (Nat.lt_succ_of_le index))).trans
      (Finset.le_sup (f:=fun pair : ℕ × ℕ => (Finset.range (K+1)).sup (U pair.1 pair.2)) mem)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) index) (hu.trans uB)


/-- Bound the odd part of the binary exponent at a fixed Fermat index, with a
fixed number of repeated primes and a fixed least one outside 65537. -/
def H1 : Prop :=
  ∀ p s k : ℕ, ∃ U : ℕ,
  ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    64 ∣ a → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (∀ d ∈ ({48, 112, 192, 272, 496, 832, 896, 1152, 1472, 1920, 1984, 2432, 3328} : Finset ℕ),
      a % (2 * d) ≠ d) →
    2 ≤ S.card → (∃ t : ℕ, 6 ≤ t ∧ 2 ^ (2 ^ t) + 1 ∣ 2 ^ a + 1) →
    S.card = s → s ≤ 1907483 → p ∈ S → p ≠ 65537 →
    (∀ z ∈ S, z ≠ 65537 → p ≤ z) → p < 1000000000 * (S.erase 65537).card →
    (1 : ℚ) / 1000000000 < ∑ z ∈ S.erase 65537, 1 / (z : ℚ) →
    padicValNat 2 a = k → a / 2 ^ k ≤ U

/-- Bound the high Fermat indices for a fixed repeated prime count and least
repeated prime outside 65537. Its entire prime power comes from other odd
components of the unitary divisor sum. -/
def H2 : Prop :=
  ∀ p s : ℕ, ∃ V : ℕ,
  ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    64 ∣ a → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (∀ d ∈ ({48, 112, 192, 272, 496, 832, 896, 1152, 1472, 1920, 1984, 2432, 3328} : Finset ℕ),
      a % (2 * d) ≠ d) →
    2 ≤ S.card → (∃ t : ℕ, 6 ≤ t ∧ 2 ^ (2 ^ t) + 1 ∣ 2 ^ a + 1) →
    S.card = s → s ≤ 1907483 → p ∈ S → p ≠ 65537 →
    (∀ z ∈ S, z ≠ 65537 → p ≤ z) → p < 1000000000 * (S.erase 65537).card →
    (1 : ℚ) / 1000000000 < ∑ z ∈ S.erase 65537, 1 / (z : ℚ) →
    50 ≤ padicValNat 2 a → ¬ p ∣ 2 ^ a + 1 →
    p ^ n.factorization p ∣ ∏ q ∈ (n.primeFactors.erase 2).erase p, (1 + q ^ n.factorization q) →
    padicValNat 2 a ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R2.H3 := by
  classical
  intro oddBound indexBound
  let U (p s k : ℕ) := (oddBound p s k).choose
  let V (p s : ℕ) := (indexBound p s).choose
  obtain ⟨M, bounds⟩ := finiteParameterBound 1907483000000000 1907484 U V
  refine ⟨M, ?_⟩
  intro n hn nonsquare S hS admissible budget n3 n5 n7 n19 stable d64 n31 n223 n607 n3967
    a64 thin large no8191 n7933 n19423 gap exclusions twoRepeated fermat
  let a := padicValNat 2 n
  let k := padicValNat 2 a
  have core : ∀ t ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), t ∣ n := by
    simp only [List.forall_mem_cons]
    exact ⟨n3,n5,n7,n19,n31,n223,n607,n3967,n7933,n19423,by simp⟩
  have mass := repeatedMassAwayFrom65537 hn hS core ((by decide : 48 ≤ 64).trans a64) gap
  obtain ⟨count,p,hp,distinct,least,small,cap⟩ := boundedRepeatedPrimes admissible budget mass
  have index : k ≤ 49 ∨ k ≤ V p S.card := by
    by_cases low : k ≤ 49
    · exact Or.inl low
    right
    have high : 50 ≤ k := Nat.lt_of_not_ge low
    have prime := ((hS p).mp hp).1
    have pbig := large p hp
    have outside : ¬p ∣ 2^a + 1 := by
      intro divides
      have order := supplier_residue (p:=p) (t:=k) prime ((by decide : 2 < 25000).trans_le pbig)
        (show 2^k ∣ a from pow_padicValNat_dvd) divides
      have ub := Nat.le_of_dvd (show 0 < p-1 by clear * - pbig; omega) order
      have lb : (2:ℕ)^51 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ high)
      norm_num at lb
      clear * - ub lb cap
      omega
    have oddSupply := oddComponentSupply hn prime ((hS p).mp hp).2.1
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans ((hS p).mp hp).2.2)
      (dvd_of_one_le_padicValNat (le_trans (by decide) a64)) outside
    have vk := (indexBound p S.card).choose_spec n hn nonsquare S hS admissible budget n3 n5 n7 n19
      stable d64 n31 n223 n607 n3967 a64 thin large no8191 n7933 n19423 gap exclusions
      twoRepeated fermat rfl count hp distinct least small mass high outside oddSupply
    exact vk
  have ub := (oddBound p S.card k).choose_spec n hn nonsquare S hS admissible budget n3 n5 n7 n19
    stable d64 n31 n223 n607 n3967 a64 thin large no8191 n7933 n19423 gap exclusions
    twoRepeated fermat rfl count hp distinct least small mass rfl
  have decomposition : 2^k * (a / 2^k) = a := Nat.mul_div_cancel' (show 2^k ∣ a from pow_padicValNat_dvd)
  change a ≤ M
  rw [← decomposition]
  exact bounds p S.card k _ cap (Nat.lt_succ_of_le count) index ub

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R2_H3_R1
