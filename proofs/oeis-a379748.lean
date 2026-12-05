import OMAStatements.S_oeis_a379748

-- Credit: @minimumnz
/-!
Every positive integer occurs infinitely often as the number of rectangles with a
prescribed number of square subarrays. A finite height set is realized at large
prime multiples of its parameter. To enlarge it by exactly one height, choose an
arithmetic progression preserving the existing small heights. A divisor sieve
controls the middle heights. Rational spacing on nondegenerate conics controls
the largest heights. All estimates and the construction are unconditional.
-/

namespace RectangleSquareCounts
open Finset Filter OMA.S_oeis_a379748

def pair (h : ℕ) := h*(h+1)
def test (Q h : ℕ) : Prop := pair h ∣ 6*Q ∧ 6*Q / pair h + h ≡ 1 [MOD 3]
def S (Q : ℕ) : Finset ℕ := (Icc 1 (6*Q)).filter (fun h => decide (pair h ∣ 6*Q) && decide ((6*Q / pair h + h)%3 = 1))
theorem memS {Q h : ℕ} (hQ : 0<Q) : h∈S Q ↔ 1≤h ∧ test Q h := by
  simp only [S, Finset.mem_filter, Finset.mem_Icc, Bool.and_eq_true, decide_eq_true_eq]
  change (1≤h ∧ h≤6*Q) ∧ pair h ∣ 6*Q ∧ (6*Q/pair h+h)%3=1 ↔ _
  constructor
  · rintro ⟨⟨hp,_⟩,hd,hm⟩
    exact ⟨hp,hd,hm⟩
  · rintro ⟨hp,hd,hm⟩
    have h1 : h≤pair h := by dsimp [pair]; nlinarith
    exact ⟨⟨hp,h1.trans (Nat.le_of_dvd (by omega) hd)⟩,hd,hm⟩
theorem size_one : S 1 = {1} := by decide

/- At sufficiently large prime multiples the available heights are exactly the saturated set. -/
theorem saturation {Q p : ℕ} (hQ : 0<Q) (hp : p.Prime) (big : 6*Q+3<p)
    (hp3 : p ≡ 1 [MOD 3]) : a (Q*p) = (S Q).card := by
  classical
  unfold a
  apply Finset.card_bij (fun u _ => u.2)
  · rintro ⟨w,h⟩ hu
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hu
    obtain ⟨⟨⟨hw,hw'⟩,⟨hh,hh'⟩⟩,hle,he⟩ := hu
    have ht : 6*Q*p = pair h * (3*w-h+1) := by simpa [pair,Nat.mul_assoc] using he
    have hpgt : h+1<p := by
      by_contra! hn
      have hbig : 6*Q<h := by omega
      have hlow : h≤3*w-h+1 := by omega
      have hs : 6*Q*p < h*(h+1) := by
        exact (Nat.mul_lt_mul_of_pos_right hbig hp.pos).trans_le (Nat.mul_le_mul_left h hn)
      dsimp [pair] at ht
      nlinarith [Nat.le_mul_of_pos_right (h*(h+1)) (show 0<3*w-h+1 by omega)]
    have cop : (pair h).Coprime p := by
      apply Nat.Coprime.mul_left
      · exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
      · exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hpgt)).symm
    have hd : pair h ∣ 6*Q := cop.dvd_of_dvd_mul_right (Dvd.intro _ ht.symm)
    have htpos : 0<pair h := by dsimp [pair]; positivity
    have eqf : 6*Q /pair h*p = 3*w-h+1 := by
      apply Nat.eq_of_mul_eq_mul_left htpos
      simpa only [←Nat.mul_assoc,Nat.mul_div_cancel' hd] using ht
    have hc := (hp3.mul_left (6*Q /pair h)).add_right h
    have hcon : (6*Q/pair h*p+h) ≡ 1 [MOD 3] := by
      rw [eqf,show 3*w-h+1+h=1+3*w by omega]
      simp [Nat.ModEq,Nat.add_mod]
    apply (memS hQ).2
    exact ⟨hh,hd, (by simpa using hc.symm.trans hcon)⟩
  · rintro ⟨w,h⟩ hu ⟨v,k⟩ hv eq
    change h=k at eq
    subst k
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hu hv
    have htpos : 0<h*(h+1) := by have := hu.1.2.1; positivity
    have hc := Nat.eq_of_mul_eq_mul_left htpos (hu.2.2.symm.trans hv.2.2)
    have := hu.2.1
    have := hv.2.1
    congr 1
    omega
  · intro h hm
    obtain ⟨hh,hd,hc⟩ := (memS hQ).1 hm
    let z := 6*Q / pair h
    have htpos : 0<pair h := by dsimp [pair]; positivity
    have hprod : pair h*z=6*Q := Nat.mul_div_cancel' hd
    have hz : 0<z := Nat.div_pos (Nat.le_of_dvd (by omega) hd) htpos
    have hle : h≤6*Q := (show h≤pair h by dsimp [pair]; nlinarith).trans (Nat.le_of_dvd (by omega) hd)
    have hm3 : z*p+h ≡ 1 [MOD 3] := by
      simpa only [mul_one] using ((hp3.mul_left z).add_right h).trans (by simpa [z] using hc : z*1+h ≡ 1 [MOD 3])
    have h3 : 3∣z*p+h-1 := hm3.symm.dvd'
    let w := (z*p+h-1)/3
    have h3w : 3*w=z*p+h-1 := Nat.mul_div_cancel' h3
    have hpair : 2*h≤pair h := by dsimp [pair]; nlinarith
    have h2 : 2*h≤6*Q := hpair.trans (Nat.le_of_dvd (by omega) hd)
    have hzp : p≤z*p := Nat.le_mul_of_pos_left p hz
    have hw : h≤w := by omega
    have he : 6*(Q*p) = h*(h+1)*(3*w-h+1) := by
      rw [show 3*w-h+1=z*p by omega, ← Nat.mul_assoc (h*(h+1)) z p,show h*(h+1)*z=6*Q from hprod, Nat.mul_assoc]
    have wn : w ≤ Q*p := by
      have h2' : 2≤h*(h+1) := by nlinarith
      have hwh : 3*w-h+1 ≥ 2*w+1 := by omega
      by_cases h1 : h=1
      · subst h; simp at he; omega
      · have h6 : 6≤h*(h+1) := Nat.mul_le_mul (by omega : 2≤h) (by omega : 3≤h+1)
        nlinarith [Nat.mul_le_mul h6 hwh]
    refine ⟨(w,h),?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
    exact ⟨⟨⟨by omega,wn⟩,⟨hh,hw.trans wn⟩⟩,hw,he⟩

theorem realized (Q B : ℕ) (hQ : 0<Q) : ∃ n>B, a n=(S Q).card := by
  obtain ⟨p,hp,hgt,hcon⟩ := Nat.exists_prime_gt_modEq_one (6*Q+B+3) (by decide : 3≠0)
  exact ⟨Q*p,(show B<p by omega).trans_le (Nat.le_mul_of_pos_left p hQ),saturation hQ hp (by omega) hcon⟩

theorem congr_test {Q L h : ℕ} (hh : 0<h) (hc : L ≡ 1 [MOD 3*pair h]) :
    test (Q*L) h ↔ test Q h := by
  have ht : 0<pair h := by dsimp [pair]; positivity
  have hmod := Nat.ModEq.of_dvd (show pair h ∣ 3*pair h from dvd_mul_left _ _) hc
  have hcop : (pair h).Coprime L := by
    rw [Nat.Coprime, Nat.gcd_rec]
    rw [show L % pair h = 1 % pair h from hmod]
    rw [←Nat.gcd_rec]
    simp
  have hc3 : L ≡ 1 [MOD 3] := hc.of_dvd (dvd_mul_right 3 _)
  have decomp (hd : pair h ∣ 6*Q) :
      6*(Q*L)/pair h=6*Q/pair h*L := by
    rw [←Nat.mul_assoc,Nat.mul_comm (6*Q) L,Nat.mul_div_assoc _ hd,Nat.mul_comm]
  have residue (hd : pair h ∣ 6*Q) :
      6*(Q*L)/pair h+h ≡ 6*Q/pair h+h [MOD 3] := by
    rw [decomp hd]
    simpa using (hc3.mul_left (6*Q/pair h)).add_right h
  constructor
  · rintro ⟨hd,hm⟩
    have h0 := hcop.dvd_of_dvd_mul_right (by simpa [Nat.mul_assoc] using hd : pair h ∣ 6*Q*L)
    exact ⟨h0,(residue h0).symm.trans hm⟩
  · rintro ⟨hd,hm⟩
    exact ⟨by simpa [Nat.mul_assoc] using dvd_mul_of_dvd_left hd L, (residue hd).trans hm⟩

/- A triangular multiplier preserves the old heights and inserts a single new one. -/
theorem added {Q l H : ℕ} (hq : 0<Q) (hH : 6*Q < H) (hl : H<l) (hl3 : l ≡ 1 [MOD 3])
    (div2 : 2 ∣ pair l)
    (low : ∀ h, 0<h → h≤H → pair l/2 ≡ 1 [MOD 3*pair h])
    (avoid : ∀ h, H<h → pair h ∣ 3*Q*pair l → h=l) :
    S (Q*(pair l/2)) = insert l (S Q) := by
  have hlp : 0<l := by omega
  have hpt : 0<pair l := by dsimp [pair]; positivity
  have hL : 0<pair l/2 := Nat.div_pos (Nat.le_of_dvd hpt div2) (by decide)
  have heq : 6*(Q*(pair l/2)) = pair l*(3*Q) := by
    have t := Nat.mul_div_cancel' div2
    calc
      _ = (2*(pair l/2))*(3*Q) := by ring
      _ = _ := by rw [t]
  have yes : l∈S (Q*(pair l/2)) := by
    apply (memS (Nat.mul_pos hq hL)).2
    refine ⟨hlp,?_,?_⟩
    · rw [heq]; exact dvd_mul_right _ _
    · rw [heq,Nat.mul_div_cancel_left _ hpt]
      exact (Nat.ModEq.modulus_mul_add (m:=3) (a:=Q) (b:=l)).trans hl3
  ext h
  rw [Finset.mem_insert]
  by_cases he : h=l
  · subst h; simp [yes]
  by_cases hh : h≤H
  · by_cases hh0 : 0<h
    · rw [memS (Nat.mul_pos hq hL),memS hq,congr_test hh0 (low h hh0 hh)]
      simp [he]
    · simp only [memS (Nat.mul_pos hq hL),memS hq,he,false_or]
      omega
  · have hnot : h ∉ S Q := by
      intro hqmem
      have h1 := ((memS hq).1 hqmem).2.1
      have h2 := Nat.le_of_dvd (by omega : 0<6*Q) h1
      have h3 : h ≤ pair h := by dsimp [pair]; nlinarith
      omega
    simp only [he,false_or,hnot,iff_false]
    intro hnew
    have hd := ((memS (Nat.mul_pos hq hL)).1 hnew).2.1
    rw [heq,Nat.mul_comm (pair l)] at hd
    exact he (avoid h (by omega) hd)

theorem factor_low {H h : ℕ} (hh : 0<h) (hle : h≤H) : pair h ∣ (H+1).factorial := by
  exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_factorial hh (by omega)) (Nat.dvd_factorial (by omega) (by omega))

theorem prep (H j : ℕ) :
    let M := 12*(H+1).factorial
    let l := 1+M*j
    l ≡ 1 [MOD 3] ∧ 2 ∣ pair l ∧
      ∀ h, 0<h → h≤H → pair l/2 ≡ 1 [MOD 3*pair h] := by
  dsimp only
  let f := (H+1).factorial
  let k := f*j
  change 1+12*f*j ≡ 1 [MOD 3] ∧ 2 ∣ pair (1+12*f*j) ∧ _
  have he : pair (1+12*f*j)=2*(1+18*k+72*k^2) := by dsimp [pair,k]; ring
  constructor
  · apply Nat.ModEq.symm
    apply Nat.modEq_of_dvd' (by omega)
    use 4*f*j
    simp <;> ring
  rw [he]
  refine ⟨dvd_mul_right _ _, ?_⟩
  intro h hh hle
  rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]
  obtain ⟨c,hc⟩ := factor_low hh hle
  have hkk : k=pair h*(c*j) := by dsimp [k,f]; rw [hc]; ring
  apply Nat.ModEq.symm
  apply Nat.modEq_of_dvd' (by omega)
  use 6*(c*j)+24*pair h*(c*j)^2
  rw [show 1+18*k+72*k^2-1=18*k+72*k^2 by omega,hkk]
  ring

noncomputable def medium (Q H M N : ℕ) : Finset ℕ := by
  classical
  exact (range (N^8)).filter fun j => ∃ h, H<h ∧ h≤N^7 ∧ pair h ∣ 3*Q*pair (1+M*(N^8+j))
noncomputable def far (Q M N : ℕ) : Finset ℕ := by
  classical
  exact (range (N^8)).filter fun j => ∃ h, N^7<h ∧ h ≠ 1+M*(N^8+j) ∧ pair h ∣ 3*Q*pair (1+M*(N^8+j))

/- The two exceptional sets together miss at least one multiplier in the progression. -/
theorem grow (hm : ∀ Q, 0<Q → ∃ H, 6*Q<H ∧ ∀ᶠ N : ℕ in Filter.atTop,
      2*(medium Q H (12*(H+1).factorial) N).card < N^8)
    (hf : ∀ Q M, 0<Q → 0<M → ∀ᶠ N : ℕ in Filter.atTop, 2*(far Q M N).card < N^8)
    (Q : ℕ) (hq : 0<Q) : ∃ R, 0<R ∧ (S R).card=(S Q).card+1 := by
  classical
  obtain ⟨H,hH,med⟩ := hm Q hq
  let M := 12*(H+1).factorial
  have mp : 0<M := by dsimp [M]; positivity
  have g := hf Q M hq mp
  obtain ⟨N,hmN,hfN,hN⟩ := (med.and (g.and (Filter.eventually_gt_atTop H))).exists
  change 2*(medium Q H M N).card < N^8 at hmN
  have cardU := Finset.card_union_le (medium Q H M N) (far Q M N)
  have hlt : ((medium Q H M N) ∪ (far Q M N)).card < (range (N^8)).card := by
    rw [card_range]; omega
  obtain ⟨j,hj,hno⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_union,not_or] at hno
  let l := 1+M*(N^8+j)
  have nle : N≤N^8 := Nat.le_self_pow (by decide) _
  have hl : H<l := by
    have := Nat.le_mul_of_pos_left (N^8+j) mp
    dsimp [l]; omega
  obtain ⟨hl3,div2,low⟩ := prep H (N^8+j)
  have avo (h : ℕ) (hh : H<h) (hd : pair h ∣ 3*Q*pair l) : h=l := by
    by_contra ne
    by_cases small : h≤N^7
    · exact hno.1 (Finset.mem_filter.mpr ⟨hj,h,hh,small,hd⟩)
    · exact hno.2 (Finset.mem_filter.mpr ⟨hj,h,by omega,ne,hd⟩)
  have hins := added hq hH hl hl3 div2 low avo
  have hn : l ∉ S Q := by
    intro hh
    have := (mem_filter.mp hh).1
    change l ∈ Icc 1 (6*Q) at this
    have := (mem_Icc.mp this).2
    omega
  refine ⟨Q*(pair l/2),Nat.mul_pos hq (Nat.div_pos (Nat.le_of_dvd (by dsimp [pair]; positivity) div2) (by decide)),?_⟩
  rw [hins,Finset.card_insert_of_notMem hn]

/- A fixed power of the divisor count is uniformly bounded by a constant times its argument. -/
set_option maxHeartbeats 1500000 in
theorem divisor_estimate : ∃ K : ℕ, 0 < K ∧ ∀ d : ℕ, 0 < d → d.divisors.card^32 ≤ K*d := by
  classical
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 32 (by norm_num : (1:ℝ)<2)).eventually_lt_const (by norm_num : (0:ℝ)<1))
  let B := (T+1)^32+2
  have hB : 0<B := by dsimp [B]; omega
  have power (e : ℕ) : (e+1)^32 ≤ B*2^e := by
    by_cases h : T≤e+1
    · have hi := hT (e+1) h
      change ((e+1:ℕ):ℝ)^32/2^(e+1)<1 at hi
      have hh := (div_lt_iff₀ (by positivity : (0:ℝ)<2^(e+1))).mp hi
      rw [one_mul] at hh
      have hk : (e+1)^32 < 2^(e+1) := by exact_mod_cast hh
      rw [pow_succ (2:ℕ) e,Nat.mul_comm (2^e) 2] at hk
      exact hk.le.trans (Nat.mul_le_mul_right (2^e) (Nat.le_add_left 2 _))
    · calc
        _ ≤ (T+1)^32 := Nat.pow_le_pow_left (by omega) _
        _ ≤ B := by dsimp [B]; omega
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  let L : ℕ := 2^32
  refine ⟨B^L,by positivity,fun d hd => ?_⟩
  have pe (p : ℕ) (hp : p∈d.primeFactors) :
      (d.factorization p+1)^32 ≤ (if p<L then B else 1)*p^(d.factorization p) := by
    let e := d.factorization p
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hs : p<L
    · rw [if_pos hs]
      exact (power e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 _))
    · rw [if_neg hs,one_mul]
      calc
        _ ≤ (2^e)^32 := Nat.pow_le_pow_left (show e+1≤2^e from Nat.lt_two_pow_self) _
        _ = L^e := by change (2^e)^32=((2:ℕ)^32)^e; rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have prodsmall : (∏ p ∈ d.primeFactors, if p<L then B else 1) ≤ B^L := by
    rw [← Finset.prod_filter]
    simp only [Finset.prod_const]
    apply Nat.pow_le_pow_right hB
    simpa using Finset.card_le_card (show d.primeFactors.filter (·<L) ⊆ range L from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have fac : (∏ p ∈ d.primeFactors, p^d.factorization p)=d := by
    exact Nat.prod_factorization_pow_eq_self hd.ne'
  rw [Nat.card_divisors hd.ne',←Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ d.primeFactors, ((if p<L then B else 1)*p^(d.factorization p)) :=
      Finset.prod_le_prod' pe
    _ ≤ _ := by rw [Finset.prod_mul_distrib,fac]; exact Nat.mul_le_mul_right _ prodsmall

theorem strip {t c z : ℕ} (ht : 0<t) (h : t∣c*z) : t/t.gcd c ∣ z := by
  have he : c*z ≡ c*0 [MOD t] := by simpa using Nat.modEq_zero_iff_dvd.mpr h
  exact Nat.modEq_zero_iff_dvd.mp (he.cancel_left_div_gcd ht)

/- Label a root by its gcd with the first consecutive factor and its quotient interval. -/
theorem local_count {D M X : ℕ} (hd : 0<D) (hm : D.Coprime M) :
    ((range X).filter (fun j => D∣(1+M*(X+j))*(1+M*(X+j)+1))).card ≤ D.divisors.card*(X/D+1) := by
  classical
  let l (j:ℕ) := 1+M*(X+j)
  let g (j:ℕ) := D.gcd (l j)
  let V := (range X).filter fun j => D∣l j*(l j+1)
  change V.card≤_
  rw [←card_range (n:=X/D+1),←card_product]
  apply card_le_card_of_injOn (fun j => (g j,j/D))
  · intro j hj
    obtain ⟨hj,_⟩ := mem_filter.mp (show j∈V from hj)
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hd.ne'⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hj).le))⟩
  intro i hi j hj he
  have eg : g i=g j := congrArg Prod.fst he
  have eq : i/D=j/D := congrArg Prod.snd he
  have da (k:ℕ) : g k∣l k := Nat.gcd_dvd_right _ _
  have db (k:ℕ) (hk:k∈V) : D/g k∣l k+1 := strip hd (mem_filter.mp hk).2
  have hab : (g i).Coprime (D/g i) := Nat.Coprime.of_dvd_left (da i)
    (Nat.Coprime.of_dvd_right (db i hi) (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)))
  have ma : l i ≡ l j [MOD g i] := (Nat.modEq_zero_iff_dvd.mpr (da i)).trans
    (Nat.modEq_zero_iff_dvd.mpr (eg ▸ da j)).symm
  have mb : l i ≡ l j [MOD D/g i] := Nat.ModEq.add_right_cancel' 1
    ((Nat.modEq_zero_iff_dvd.mpr (db i hi)).trans (Nat.modEq_zero_iff_dvd.mpr (eg ▸ db j hj)).symm)
  have mm := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨ma,mb⟩
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left D (l i))] at mm
  have mj := Nat.ModEq.add_left_cancel' X (Nat.ModEq.cancel_left_of_coprime hm (Nat.ModEq.add_left_cancel' 1 mm))
  have ri := Nat.div_add_mod i D
  have rj := Nat.div_add_mod j D
  change i%D=j%D at mj
  rw [eq,mj] at ri
  exact ri.symm.trans rj

theorem fixed_height {h Q f X : ℕ} (hh : 0<h) :
    let t := h*(h+1)
    let D := t/t.gcd (6*Q)
    let M := 12*f
    ((range X).filter (fun j => t∣3*Q*((1+M*(X+j))*(1+M*(X+j)+1)))).card ≤
      D.divisors.card*(X/D+1) := by
  classical
  dsimp only
  let t := h*(h+1)
  let D := t/t.gcd (6*Q)
  let M := 12*f
  let l (j:ℕ) := 1+M*(X+j)
  let L (j:ℕ) := 1+18*(f*(X+j))+72*(f*(X+j))^2
  let V := (range X).filter (fun j => t∣3*Q*(l j*(l j+1)))
  change V.card ≤ D.divisors.card*(X/D+1)
  have ht : 0<t := by dsimp [t]; positivity
  have hd : 0<D := Nat.div_pos (Nat.le_of_dvd ht (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ ht)
  have split (j:ℕ) : l j*(l j+1)=2*L j := by dsimp [l,M,L]; ring
  have divides (j:ℕ) (hj:j∈V) : D∣L j := by
    have h := (mem_filter.mp hj).2
    rw [split] at h
    exact strip ht (by convert h using 1 <;> ring)
  by_cases neV : V.Nonempty
  · obtain ⟨a,ha⟩ := neV
    have ml : L a ≡ 1 [MOD 6*f] := by
      apply Nat.ModEq.symm
      apply Nat.modEq_of_dvd' (by dsimp [L]; omega)
      use 3*(X+a)+12*f*(X+a)^2
      dsimp [L]
      rw [show ∀ z w:ℕ,1+z+w-1=z+w by omega]
      ring
    have hc : (L a).Coprime (6*f) := Nat.coprime_of_mul_modEq_one 1 (by simpa using ml)
    have hc2 : (L a).Coprime 2 := Nat.Coprime.of_dvd_right (by use 3*f; ring) hc
    have hm : D.Coprime M := Nat.Coprime.of_dvd_left (divides a ha)
      (by simpa [M,show 12*f=2*(6*f) by ring] using hc2.mul_right hc)
    apply le_trans (Finset.card_le_card (t := (range X).filter (fun j => D∣l j*(l j+1))) ?_) (local_count hd hm)
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,by rw [split]; exact dvd_mul_of_dvd_right (divides j hj) _⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp neV]

def den (Q h : ℕ) : ℕ := h*(h+1)/(h*(h+1)).gcd (6*Q)
theorem den_bounds {Q h : ℕ} (hq : 0<Q) (hh : 0<h) :
    0<den Q h ∧ h^2≤6*Q*(den Q h) ∧ den Q h≤2*h^2 := by
  let t := h*(h+1)
  let g := t.gcd (6*Q)
  have ht : 0<t := by dsimp [t]; positivity
  have hgd : g∣t := Nat.gcd_dvd_left _ _
  have hg : g≤6*Q := Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right _ _)
  change 0<t/g ∧ h^2≤6*Q*(t/g) ∧ t/g≤2*h^2
  refine ⟨Nat.div_pos (Nat.le_of_dvd ht hgd) (Nat.gcd_pos_of_pos_left _ ht),?_,?_⟩
  · calc
      _ ≤ t := by dsimp [t]; nlinarith
      _ = g*(t/g) := (Nat.mul_div_cancel' hgd).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hg
  · exact (Nat.div_le_self _ _).trans (by dsimp [t]; nlinarith [Nat.le_mul_self h])

noncomputable def weight (Q h : ℕ) : ℝ := ((den Q h).divisors.card:ℝ)/(den Q h:ℝ)

/- The main terms of the congruence sieve are bounded by a convergent p-series. -/
theorem weight_sum {Q K : ℕ} (hq : 0<Q) (hk : 0<K)
    (bd : ∀ d : ℕ, 0<d → d.divisors.card^32≤K*d) : Summable (weight Q) := by
  let C : ℝ := Real.sqrt (2*K)*(6*Q)
  have hs : Summable (fun h:ℕ => C*(h:ℝ)^(-(3/2):ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2):ℝ) < -1)).mul_left C
  apply Summable.of_nonneg_of_le (fun h => by dsimp [weight]; positivity) _ hs
  intro h
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [weight,den]
  let d := den Q h
  let v := d.divisors.card
  obtain ⟨hd,hl,hu⟩ := den_bounds hq hh
  have hv : v^4 ≤ v^32 := by
    by_cases hz : v=0
    · simp [hz]
    · exact Nat.pow_le_pow_right (by omega) (by decide)
  have hv4 : v^4≤K*(2*h^2) := hv.trans ((bd d hd).trans (Nat.mul_le_mul_left _ hu))
  have hv2 : v^2≤(2*K)*h := by
    by_contra! hn
    have hs := Nat.mul_self_lt_mul_self hn
    have hK : 1≤2*K := by omega
    have hK2 := Nat.mul_le_mul_right (h^2) (Nat.le_mul_self (2*K))
    nlinarith only [hs,hv4,hK2]
  have hvR : (v:ℝ) ≤ Real.sqrt (2*K)*Real.sqrt h := by
    rw [←Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hv2
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hlR : (h:ℝ)^2 ≤ (6*Q:ℝ)*d := by exact_mod_cast hl
  have pw : (h:ℝ)^(-(3/2):ℝ)*(h:ℝ)^2=Real.sqrt h := by
    rw [←Real.rpow_two,←Real.rpow_add hhR,show (-(3/2):ℝ)+2=1/2 by norm_num,Real.sqrt_eq_rpow]
  change (v:ℝ)/d ≤ C*(h:ℝ)^(-(3/2):ℝ)
  apply (div_le_iff₀ hdR).mpr
  apply (le_of_mul_le_mul_right (a:=(h:ℝ)^2) · (by positivity))
  calc
    _ ≤ (Real.sqrt (2*K)*Real.sqrt h)*((6*Q:ℝ)*d) := mul_le_mul hvR hlR (by positivity) (by positivity)
    _ = (C*(h:ℝ)^(-(3/2):ℝ)*d)*(h:ℝ)^2 := by dsimp [C]; rw [←pw]; ring

theorem tail_small {Q : ℕ} (hs : Summable (weight Q)) :
    ∃ H, 6*Q<H ∧ ∀ Y : ℕ, ∑ h ∈ Ioc H Y, weight Q h < 1/8 := by
  have hlim := hs.hasSum.tendsto_sum_nat
  have ev := hlim.eventually_const_lt (show (∑' h, weight Q h)-1/8 < ∑' h, weight Q h by linarith)
  obtain ⟨H,hh,hbig⟩ := (ev.and (eventually_gt_atTop (6*Q))).exists
  refine ⟨H,hbig,fun Y => ?_⟩
  have dis : Disjoint (range H) (Ioc H Y) := Finset.disjoint_left.mpr (fun x hx hy =>
    (mem_range.mp hx).asymm (mem_Ioc.mp hy).1)
  have htot := hs.sum_le_tsum (range H ∪ Ioc H Y) (fun x _ => by dsimp [weight]; positivity)
  rw [sum_union dis] at htot
  linarith

/- Sum the root counts over middle heights, retaining a separate bound for the rounding errors. -/
open Classical in
theorem medium_estimate {Q : ℕ} (hq : 0<Q) :
    ∃ H, 6*Q<H ∧ ∀ᶠ N : ℕ in atTop, 2*((range (N^8)).filter (fun j => ∃ h, H<h ∧ h≤N^7 ∧
      h*(h+1)∣3*Q*((1+12*(H+1).factorial*(N^8+j))*(1+12*(H+1).factorial*(N^8+j)+1)))).card < N^8 := by
  classical
  obtain ⟨K,hK,bd⟩ := divisor_estimate
  obtain ⟨H,hH,tail⟩ := tail_small (weight_sum hq hK bd)
  refine ⟨H,hH,?_⟩
  filter_upwards [eventually_gt_atTop (2*K*8^32+1)] with N hN
  have hn : 0<N := by omega
  let X := N^8
  let M := 12*(H+1).factorial
  let l (j:ℕ) := 1+M*(X+j)
  let V (h:ℕ) := (range X).filter (fun j => h*(h+1)∣3*Q*(l j*(l j+1)))
  let T := Ioc H (N^7)
  let U := (range X).filter (fun j => ∃ h, H<h ∧ h≤N^7 ∧ h*(h+1)∣3*Q*(l j*(l j+1)))
  change 2*U.card<X
  have incl : U ⊆ T.biUnion V := by
    intro j hj
    obtain ⟨hj,h,hl,hu,hd⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨h,mem_Ioc.mpr ⟨hl,hu⟩,mem_filter.mpr ⟨hj,hd⟩⟩
  have per (h:ℕ) (hh:h∈T) : ((V h).card:ℝ) ≤ (X:ℝ)*weight Q h+(N:ℝ)/8 := by
    let d := den Q h
    let v := d.divisors.card
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hh
    have hp : 0<h := by omega
    obtain ⟨hd,_,hup⟩ := den_bounds hq hp
    have base : (V h).card ≤ v*(X/d+1) := fixed_height (Q:=Q) (f:=(H+1).factorial) (X:=X) hp
    have hv : 8*v ≤ N := by
      by_contra! hc
      have lo := Nat.pow_lt_pow_left hc (by decide : 32≠0)
      have up : v^32 ≤ K*(2*(N^7)^2) := (bd d hd).trans (Nat.mul_le_mul_left K
        (hup.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))))
      have lim : 8^32*(K*(2*(N^7)^2)) < N^32 := calc
        _ = (2*K*8^32)*N^14 := by ring
        _ < N*N^14 := Nat.mul_lt_mul_of_pos_right ((Nat.le_succ _).trans_lt hN) (by positivity)
        _ = N^15 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hn (by decide)
      rw [Nat.mul_pow] at lo
      exact (not_lt_of_ge (Nat.mul_le_mul_left (8^32) up)) (lim.trans lo)
    have hvR : (8:ℝ)*v≤N := by exact_mod_cast hv
    have hbR : ((V h).card:ℝ) ≤ (v:ℝ)*(((X/d:ℕ):ℝ)+1) := by exact_mod_cast base
    calc
      _ ≤ _ := hbR
      _ ≤ (v:ℝ)*((X:ℝ)/d+1) := mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le (le_refl (1:ℝ))) (by positivity)
      _ = (X:ℝ)*weight Q h+v := by change _= (X:ℝ)*((v:ℝ)/d)+v; ring
      _ ≤ _ := by linarith
  have cNat : U.card ≤ ∑ h ∈ T, (V h).card := (card_le_card incl).trans card_biUnion_le
  have cReal : (U.card:ℝ) ≤ ∑ h ∈ T, ((V h).card:ℝ) := by exact_mod_cast cNat
  have cT : T.card ≤ N^7 := by simp [T,Nat.card_Ioc]
  have cTR : (T.card:ℝ) ≤ (N:ℝ)^7 := by exact_mod_cast cT
  have hx : (0:ℝ)<X := by dsimp [X]; positivity
  have final : (U.card:ℝ)<(X:ℝ)/2 := calc
    _ ≤ ∑ h ∈ T, ((X:ℝ)*weight Q h+(N:ℝ)/8) := cReal.trans (sum_le_sum per)
    _ = (X:ℝ)*(∑ h ∈ T, weight Q h)+T.card*((N:ℝ)/8) := by rw [sum_add_distrib,←mul_sum]; simp
    _ < (X:ℝ)*(1/8)+(N:ℝ)^7*((N:ℝ)/8) := add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (tail (N^7)) hx) (mul_le_mul_of_nonneg_right cTR (by positivity))
    _ ≤ _ := by dsimp [X]; push_cast; nlinarith only [show 0≤(N:ℝ)^8 by positivity]
  exact_mod_cast (show 2*(U.card:ℝ)<(X:ℝ) by linarith)

/- Two equal slopes on the same nondegenerate conic have identical numerators. -/
theorem slopes_distinct {C m x y u v : ℕ} (hy : 0 < y) (hv : 0<v)
    (h1 : C*x^2+m=m*y^2+C) (h2 : C*u^2+m=m*v^2+C)
    (hneq : m ≠ C) (he : x*v=u*y) : x=u := by
  have hC : (C:ℤ)-(m:ℤ)≠0 := sub_ne_zero.mpr (by exact_mod_cast hneq.symm)
  have hx : (C:ℤ)*(x:ℤ)^2+m=m*(y:ℤ)^2+C := by exact_mod_cast h1
  have hu : (C:ℤ)*(u:ℤ)^2+m=m*(v:ℤ)^2+C := by exact_mod_cast h2
  have he' : (x:ℤ)*v=u*(y:ℤ) := by exact_mod_cast he
  have prod : ((C:ℤ)-m)*((y:ℤ)^2-(v:ℤ)^2)=0 := by
    linear_combination (v:ℤ)^2 * hx - (y:ℤ)^2 * hu - (C:ℤ)*((x:ℤ)*v+u*y)*he'
  have e := (mul_eq_zero.mp prod).resolve_left hC
  have : y=v := by
    have : (y:ℤ)^2=(v:ℤ)^2 := sub_eq_zero.mp e
    exact_mod_cast (sq_eq_sq₀ (Int.natCast_nonneg y) (Int.natCast_nonneg v)).mp this
  subst v
  exact Nat.eq_of_mul_eq_mul_right hy he

theorem gap {x y u v A : ℕ} (hy : 0 < y) (hv : 0<v) (hyA : y≤A) (hvA : v≤A)
    (hlt : x*v<u*y) :
    (A:ℝ)^2*(x:ℝ)/y+1 ≤ (A:ℝ)^2*(u:ℝ)/v := by
  have hsep : (x:ℝ)*(v:ℝ)+1 ≤ (u:ℝ)*(y:ℝ) := by exact_mod_cast hlt
  have hypos : (0:ℝ)<y := by exact_mod_cast hy
  have hvpos : (0:ℝ)<v := by exact_mod_cast hv
  have hp : (y:ℝ)*v ≤ (A:ℝ)^2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul hyA hvA
  rw [div_add_one hypos.ne',div_le_div_iff₀ hypos hvpos]
  nlinarith [mul_le_mul_of_nonneg_left hsep (sq_nonneg (A:ℝ))]

/- After scaling, distinct rational slopes occupy different integral intervals. -/
theorem packing {C m U E : ℕ} (hm : m ≠ C) (center : ℝ)
    {s : Finset ℕ} (x y : ℕ → ℕ) (xin : Set.InjOn x s)
    (hy : ∀ j ∈ s, 0 < y j ∧ y j≤U)
    (norm : ∀ j ∈ s, C*(x j)^2 + m = m*(y j)^2 + C)
    (band : ∀ j ∈ s, |(U:ℝ)^2*(x j:ℝ)/(y j:ℝ)-center| ≤ (E:ℝ)) :
    s.card ≤ 2*E+1 := by
  let key (j : ℕ) := (U:ℝ)^2*(x j:ℝ)/(y j:ℝ)-center+E
  have hkey (j : ℕ) (hj : j∈s) : 0≤key j ∧ key j ≤ 2*E := by
    obtain ⟨lo,hi⟩ := abs_le.mp (band j hj)
    dsimp [key]; constructor <;> linarith
  have hmap (j : ℕ) (hj : j∈s) : ⌊key j⌋₊ ∈ range (2*E+1) := by
    simp only [mem_range]
    have := Nat.floor_le (hkey j hj).1
    have hle : (⌊key j⌋₊:ℝ) ≤ ((2*E:ℕ):ℝ) := by
      push_cast; exact this.trans (hkey j hj).2
    exact Nat.lt_succ_of_le (by exact_mod_cast hle)
  have hinj : Set.InjOn (fun j => ⌊key j⌋₊) s := by
    intro i hi j hj he
    have small (a b : ℕ) (ha : a∈s) (hb : b∈s) (hk : ⌊key a⌋₊=⌊key b⌋₊) :
        ¬ x a*y b < x b*y a := by
      intro hh
      have hg := gap (hy a ha).1 (hy b hb).1 (hy a ha).2 (hy b hb).2 hh
      have below := Nat.lt_floor_add_one (key b)
      have above := Nat.floor_le (hkey a ha).1
      rw [←hk] at below
      dsimp only [key] at below above
      linarith
    have eq : x i*y j=x j*y i := le_antisymm (Nat.le_of_not_gt (small j i hj hi he.symm))
      (Nat.le_of_not_gt (small i j hi hj he))
    exact xin hi hj (slopes_distinct (hy i hi).1 (hy j hj).1 (norm i hi) (norm j hj) hm eq)
  simpa using Finset.card_le_card_of_injOn (fun j=>⌊key j⌋₊) (fun _ hj=>hmap _ hj) hinj

theorem centered_band {C m x y U L E : ℕ} (hc : 0 < C) (hm : 0 < m) (hy : 0 < y)
    (hL : L≤y) (he : C*x^2+m=m*y^2+C)
    (bound : U^2*(C+m) ≤ E*L^2) :
    |(U:ℝ)^2*(x:ℝ)/(y:ℝ)-(U:ℝ)^2*Real.sqrt ((m:ℝ)/C)| ≤ (E:ℝ) := by
  have hC : (0:ℝ)<C := by exact_mod_cast hc
  have hM : (0:ℝ) < m := by exact_mod_cast hm
  have hY : (0:ℝ)<y := by exact_mod_cast hy
  let z := Real.sqrt ((m:ℝ)/C)
  have sqz : z^2=(m:ℝ)/C := Real.sq_sqrt (by positivity)
  have zp : 0≤z := Real.sqrt_nonneg _
  have mC : 1 ≤ (m:ℝ)*C := by exact_mod_cast (Nat.mul_pos hm hc)
  have z1 : 1 ≤ (C:ℝ)*z := by
    have hz : ((C:ℝ)*z)^2=(m:ℝ)*C := by rw [mul_pow,sqz]; field_simp
    nlinarith [mul_nonneg hC.le zp]
  let r := (x:ℝ)/y
  have rp : 0≤r := by dsimp [r]; positivity
  have fac : 1≤(C:ℝ)*(r+z) := by nlinarith [mul_nonneg hC.le rp]
  have id : ((C:ℝ)*(r+z))*(r-z)*(y:ℝ)^2=(C:ℝ)-m := by
    have hn : (C:ℝ)*(x:ℝ)^2+m=m*(y:ℝ)^2+C := by exact_mod_cast he
    calc
      _ = (C:ℝ)*(r^2-z^2)*(y:ℝ)^2 := by ring
      _ = _ := by dsimp only [r]; rw [sqz]; field_simp; nlinarith
  have absid := congrArg abs id
  simp only [abs_mul,abs_of_nonneg (show 0≤(C:ℝ)*(r+z) by linarith),abs_of_nonneg (sq_nonneg (y:ℝ))] at absid
  have num : |(C:ℝ)-m|≤(C:ℝ)+m := by simpa using abs_sub_le (C:ℝ) 0 (m:ℝ)
  have hyL : (L:ℝ)^2≤(y:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hL 2
  have est : (y:ℝ)^2*|r-z|≤(C:ℝ)+m := by
    nlinarith [mul_nonneg (sub_nonneg.mpr fac) (mul_nonneg (abs_nonneg (r-z)) (sq_nonneg (y:ℝ)))]
  have bnd : (U:ℝ)^2*((C:ℝ)+m)≤(E:ℝ)*(L:ℝ)^2 := by exact_mod_cast bound
  have res : (U:ℝ)^2*|r-z| ≤ (E:ℝ) := by
    apply (le_of_mul_le_mul_right (a:=(y:ℝ)^2) ?_ (by positivity : (0:ℝ)<(y:ℝ)^2))
    nlinarith [mul_le_mul_of_nonneg_left est (sq_nonneg (U:ℝ)),mul_le_mul_of_nonneg_left hyL (Nat.cast_nonneg E)]
  change |(U:ℝ)^2*(x:ℝ)/y-(U:ℝ)^2*z|≤_
  rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (U:ℝ))]
  exact res

/- Group the large heights by conic parameter and pack the scaled slopes for each parameter. -/
open Classical in
theorem large_estimate {Q M : ℕ} (hq : 0<Q) (hm : 0<M) :
    ∀ᶠ N : ℕ in atTop, 2*((range (N^8)).filter (fun j => ∃ h, N^7<h ∧
      h ≠ 1+M*(N^8+j) ∧ h*(h+1) ∣ 3*Q*((1+M*(N^8+j))*(1+M*(N^8+j)+1)))).card < N^8 := by
  classical
  let C := 3*Q
  let A := (C+1)*(8*M+8)
  have hC : 0<C := by dsimp [C]; omega
  have hA : 0<A := by dsimp [A]; positivity
  have hAC : C≤A := by dsimp [A]; nlinarith
  filter_upwards [eventually_gt_atTop (100*A^8+2)] with N hN
  have hn : 0<N := by omega
  let l (j:ℕ) := 1+M*(N^8+j)
  let x (j:ℕ) := 2*l j+1
  let U := A*N^8
  let K := A^3*N^2
  let E := 2*A^5*N^4
  let S := (range (N^8)).filter (fun j => ∃ h, N^7<h ∧ h ≠ l j ∧ h*(h+1)∣C*(l j*(l j+1)))
  change 2*S.card<N^8
  let witness (j:ℕ) := if hj : j∈S then Classical.choose (mem_filter.mp hj).2 else 0
  have spec (j : ℕ) (hj : j∈S) : N^7<witness j ∧ witness j ≠ l j ∧
      witness j*(witness j+1)∣C*(l j*(l j+1)) := by
    simpa only [witness,dif_pos hj] using Classical.choose_spec (mem_filter.mp hj).2
  let mult (j:ℕ) := C*(l j*(l j+1))/(witness j*(witness j+1))
  let y (j:ℕ) := 2*witness j+1
  have decomp (j : ℕ) (hj : j∈S) :
      mult j*(witness j*(witness j+1))=C*(l j*(l j+1)) := Nat.div_mul_cancel (spec j hj).2.2
  have positive (j : ℕ) (hj : j∈S) : 0 < mult j := by
    have := decomp j hj
    have hlj : 0<l j := by dsimp [l]; omega
    by_contra! hzero
    have hh : mult j=0 := Nat.eq_zero_of_le_zero hzero
    rw [hh,zero_mul] at this
    exact (Nat.ne_of_gt (Nat.mul_pos hC (Nat.mul_pos hlj (by omega)))) this.symm
  have neq (j : ℕ) (hj : j∈S) : mult j ≠ C := by
    intro eq
    have hd := decomp j hj
    rw [eq] at hd
    have he := Nat.eq_of_mul_eq_mul_left hC hd
    apply (spec j hj).2.1
    rcases lt_trichotomy (witness j) (l j) with h|h|h
    · nlinarith [Nat.mul_self_lt_mul_self h]
    · exact h
    · nlinarith [Nat.mul_self_lt_mul_self h]
  have lbd (j : ℕ) (hj : j∈S) : l j+1 ≤ (2*M+2)*N^8 := by
    have h := Nat.le_of_lt (mem_range.mp (mem_filter.mp hj).1)
    have hN8 : 1≤N^8 := Nat.one_le_pow _ _ hn
    dsimp [l]
    nlinarith [Nat.mul_le_mul_left M h]
  have upperY (j : ℕ) (hj : j∈S) : y j ≤ U := by
    have hd := decomp j hj
    have pp := positive j hj
    have lw := lbd j hj
    have hh : witness j ≤ C*(l j+1) := by
      by_contra! h
      have hsq := Nat.mul_self_lt_mul_self h
      nlinarith [Nat.mul_le_mul_right (witness j*(witness j+1)) pp,
        Nat.mul_le_mul_left ((l j+1)^2) (Nat.le_mul_self C)]
    dsimp [y,U,A]
    nlinarith [Nat.mul_le_mul_left C lw, Nat.one_le_pow 8 N hn]
  have mult_bound (j : ℕ) (hj : j∈S) : mult j ≤ K := by
    have hd := decomp j hj
    have hh := (spec j hj).1.le
    have hl := lbd j hj
    have ha : 2*M+2 ≤ A := by dsimp [A]; nlinarith
    have hl2 : l j+1≤A*N^8 := hl.trans (Nat.mul_le_mul_right _ ha)
    have hi : mult j*((N^7)^2) ≤ C*((A*N^8)^2) := calc
      _ ≤ mult j*(witness j*(witness j+1)) := by
        rw [sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hh (hh.trans (Nat.le_succ _)))
      _ = _ := hd
      _ ≤ _ := by
        rw [sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ((Nat.le_succ _).trans hl2) hl2)
    suffices mult j * ((N^7)^2) ≤ K * ((N^7)^2) by exact Nat.le_of_mul_le_mul_right this (by positivity)
    calc
      _ ≤ _ := hi
      _ ≤ A*((A*N^8)^2) := Nat.mul_le_mul_right _ hAC
      _ = _ := by dsimp [K]; ring
  have conic (j : ℕ) (hj : j∈S) :
      C*(x j)^2+mult j=mult j*(y j)^2+C := by
    have hd := decomp j hj
    dsimp [x,y]; nlinarith
  let fibre (m:ℕ) := S.filter (fun j => mult j=m)
  have fibre_bound (m : ℕ) : (fibre m).card ≤ 2*E+1 := by
    by_cases hem : (fibre m).Nonempty
    · obtain ⟨j,hj⟩ := hem
      obtain ⟨hj0,ej⟩ := mem_filter.mp hj
      have hmC : m≠C := ej ▸ neq j hj0
      have hmpos : 0 < m := ej ▸ positive j hj0
      apply packing hmC ((U:ℝ)^2*Real.sqrt ((m:ℝ)/C)) x y
      · intro i hi j hj e
        change 2*(1+M*(N^8+i))+1=2*(1+M*(N^8+j))+1 at e
        have : M*(N^8+i)=M*(N^8+j) := by omega
        have := Nat.eq_of_mul_eq_mul_left hm this
        omega
      · intro i hi
        exact ⟨by dsimp [y]; omega,upperY i (mem_filter.mp hi).1⟩
      · intro i hi
        obtain ⟨hi0,ei⟩ := mem_filter.mp hi
        simpa only [ei] using conic i hi0
      · intro i hi
        obtain ⟨hi0,ei⟩ := mem_filter.mp hi
        have hlow := (spec i hi0).1
        have hcon : C*(x i)^2+m=m*(y i)^2+C := by simpa only [ei] using conic i hi0
        apply centered_band hC hmpos (by dsimp [y]; omega) (show N^7≤y i by dsimp [y]; omega) hcon
        have hcK : C≤K := hAC.trans (by dsimp [K]; nlinarith [Nat.one_le_pow 2 N hn,Nat.le_self_pow (by decide : 3≠0) A,Nat.le_mul_of_pos_right (A^3) (by positivity : 0<N^2)])
        have hmK := ej ▸ mult_bound j hj0
        calc
          _ ≤ U^2*(2*K) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by dsimp [U,K,E]; ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hem]
  have cover : S ⊆ (range (K+1)).biUnion fibre := by
    intro j hj
    exact mem_biUnion.mpr ⟨mult j,mem_range.mpr (Nat.lt_succ_of_le (mult_bound j hj)),mem_filter.mpr ⟨hj,rfl⟩⟩
  have size := (Finset.card_le_card cover).trans (card_biUnion_le_card_mul (range (K+1)) fibre (2*E+1) (fun m _=>fibre_bound m))
  rw [card_range] at size
  have hpK : 0<K := by dsimp [K]; positivity
  have hpE : 0<E := by dsimp [E]; positivity
  have bound : 2*S.card ≤ 24*A^8*N^6 := calc
    _ ≤ 2*((K+1)*(2*E+1)) := Nat.mul_le_mul_left _ size
    _ ≤ 2*((2*K)*(3*E)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ = _ := by dsimp [K,E]; ring
  have growth : 24*A^8<N^2 := by nlinarith [Nat.le_self_pow (by decide : 2≠0) N]
  exact bound.trans_lt (by simpa [←pow_add] using Nat.mul_lt_mul_of_pos_right growth (by positivity : 0<N^6))

/-- Each positive multiplicity is realized beyond any prescribed bound. -/
theorem unbounded (k B : ℕ) (hk : 1≤k) : ∃ n>B, a n=k := by
  have every (i : ℕ) : ∃ Q, 0<Q ∧ (S Q).card=i+1 := by
    induction i with
    | zero => exact ⟨1,by decide, by rw [size_one]; simp⟩
    | succ i ih =>
      obtain ⟨Q,hq,hs⟩ := ih
      obtain ⟨R,hr,hR⟩ := grow (fun _ h => medium_estimate h)
        (fun _ _ h h' => large_estimate h h') Q hq
      exact ⟨R,hr,by omega⟩
  obtain ⟨Q,hq,hk'⟩ := every (k-1)
  obtain ⟨n,hn,ha⟩ := realized Q B hq
  exact ⟨n,hn,by omega⟩

end RectangleSquareCounts

theorem OMA.solution : type_of% @OMA.S_oeis_a379748.main := by
  intro k hk
  exact RectangleSquareCounts.unbounded k 0 hk
