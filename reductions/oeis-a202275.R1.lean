import OMAStatements.S_oeis_a202275

/-!
# Krizek's divisor-sum conjecture
A202275 (2011), https://oeis.org/A202275 . The general asymptotic density
of the inputs was studied by Erdős and Dressler. This reduction derives an
effective rational upper bound by Möbius inversion, proves both parity
classifications of divisor sums and verifies the sharp small extrema.
The two remaining certificates are the 1,160 finite dyadic grid counts and
the q=4 case of a published prime progression estimate. The written proof including
the finite computation and the application of Bennett–Martin–O'Bryant–Rechnitzer
is at https://github.com/Mapika/open-math-agents/tree/7525ac6dc27ec1e1b07b7f044fd826e73aebed7b/research/divisor-sum-difference .
-/

namespace Krizek
open OMA.S_oeis_a202275 ArithmeticFunction
open scoped Classical

private def entries (n : ℕ) := (Finset.Icc 1 n).filter fun k => sigma 1 k ≤ n
private def values (n : ℕ) := (entries n).image (sigma 1)

theorem self_le_sigma (k : ℕ) (hk : 0<k) : k ≤ sigma 1 k := by
  rw [sigma_one_apply]
  have mem : k∈k.divisors := Nat.mem_divisors.mpr ⟨dvd_refl k,hk.ne'⟩
  exact Finset.single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _) mem

theorem mem_values {n y : ℕ} : y∈values n ↔ y≤n ∧ ∃ k : ℕ, 0<k ∧ sigma 1 k=y := by
  simp only [values,entries,Finset.mem_image,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨k,⟨⟨hk,_⟩,ub⟩,rfl⟩; exact ⟨ub,k,hk,rfl⟩
  · rintro ⟨yn,k,hk,rfl⟩
    exact ⟨k,⟨⟨hk,(self_le_sigma k hk).trans yn⟩,yn⟩,rfl⟩

theorem value_identity (n : ℕ) : a n = (countSigmaLe n:ℤ)+(values n).card-n := by
  let span := Finset.Icc 1 n
  have subset : values n ⊆ span := by
    intro y hy
    obtain ⟨lb,k,hk,rfl⟩ := mem_values.mp hy
    exact Finset.mem_Icc.mpr ⟨hk.trans_le (self_le_sigma _ hk),lb⟩
  have missing : span.filter (fun k => k ∉ (Finset.Icc 1 k).image (sigma 1)) = span \ values n := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_image,Finset.mem_Icc,mem_values]
    constructor
    · rintro ⟨yh,non⟩
      refine ⟨yh,?_⟩
      rintro ⟨_,k,hk,rfl⟩
      exact non ⟨k,⟨hk,self_le_sigma _ hk⟩,rfl⟩
    · rintro ⟨yh,non⟩
      refine ⟨yh,?_⟩
      rintro ⟨k,⟨hk,_⟩,eq⟩
      exact non ⟨(Finset.mem_Icc.mp yh).2,k,hk,eq⟩
  have count := Finset.card_sdiff_add_card_eq_card subset
  have sz : span.card=n := by simp [span]
  unfold a countNonSigma
  change (countSigmaLe n:ℤ)-(↑(span.filter _).card:ℤ)=_
  rw [missing]
  omega

theorem four_count {n : ℕ} : ((values n).filter (fun y => 4∣y)).card ≤ n/4 := by
  have sub : ((values n).filter (fun y => 4∣y)) ⊆ (Finset.Icc 1 (n/4)).image (4*·) := by
    intro y hy
    obtain ⟨mem,⟨t,ht⟩⟩ := Finset.mem_filter.mp hy
    obtain ⟨yn,k,hk,hsk⟩ := mem_values.mp mem
    have yp := (self_le_sigma _ hk)
    exact Finset.mem_image.mpr ⟨t,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,ht.symm⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

theorem odd_count {n : ℕ}
    (shape : ∀ k : ℕ, 0<k → Odd (sigma 1 k) → ∃ t : ℕ, k=t^2 ∨ k=2*t^2) :
    ((values n).filter Odd).card ≤ 2*n.sqrt := by
  let box := Finset.Icc 1 n.sqrt
  let one := box.image fun t => sigma 1 (t^2)
  let two := box.image fun t => sigma 1 (2*t^2)
  have sub : ((values n).filter Odd) ⊆ one ∪ two := by
    intro y hy
    obtain ⟨yv,odd⟩ := Finset.mem_filter.mp hy
    obtain ⟨yn,k,hk,rfl⟩ := mem_values.mp yv
    have kn := (self_le_sigma k hk).trans yn
    obtain ⟨t,ht|ht⟩ := shape k hk odd
    · subst k
      have tr : t≤n.sqrt := Nat.le_sqrt.mpr (by nlinarith)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t,Finset.mem_Icc.mpr ⟨by by_contra! he; interval_cases t; simp_all,tr⟩,rfl⟩)
    · subst k
      have tr : t≤n.sqrt := Nat.le_sqrt.mpr (by nlinarith)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,Finset.mem_Icc.mpr ⟨by by_contra! he; interval_cases t; simp_all,tr⟩,rfl⟩)
  have sz : box.card=n.sqrt := by simp [box]
  have c1 : one.card≤box.card := Finset.card_image_le
  have c2 : two.card≤box.card := Finset.card_image_le
  have cu := Finset.card_union_le one two
  have cs := Finset.card_le_card sub
  omega
end Krizek


namespace SigmaShapes
open ArithmeticFunction Finset

private theorem pow_sig_parity {p e : ℕ} (hp : p.Prime) (oddp : Odd p) :
    sigma 1 (p^e) % 2 = (e+1)%2 := by
  have h : p ≡ 1 [MOD 2] := Nat.odd_iff.mp oddp
  have H := Nat.ModEq.sum (s:=range (e+1)) (fun j _ => h.pow j)
  simpa [Nat.ModEq, sigma_one_apply_prime_pow hp] using H

private theorem paired (p j : ℕ) :
    p+1 ∣ ∑ i ∈ range (2*j+2), p^i := by
  induction j with
  | zero => simp [sum_range_succ, add_comm]
  | succ j ih =>
    rw [show 2*(j+1)+2=2*j+2+1+1 by omega, sum_range_succ, sum_range_succ, add_assoc]
    apply dvd_add ih
    rw [pow_succ]
    exact ⟨p^(2*j+2),by ring⟩

private theorem split_mod {a b : ℕ} (h : a*b%4=2) :
    (a%4=2 ∧ Odd b) ∨ (Odd a ∧ b%4=2) := by
  rw [Nat.mul_mod] at h
  simp only [Nat.odd_iff]
  have ha:= Nat.mod_lt a (by decide : 0<4)
  have hb:= Nat.mod_lt b (by decide : 0<4)
  rw [← Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4), ← Nat.mod_mod_of_dvd b (by decide : 2 ∣ 4)]
  interval_cases a%4 <;> interval_cases b%4 <;> simp_all

private theorem odd_shapes (m : ℕ) (hm : Odd m) :
    (Odd (sigma 1 m) → ∃ t : ℕ, Odd t ∧ m=t^2) ∧
    (sigma 1 m % 4 = 2 → ∃ p t : ℕ, p.Prime ∧ p%4=1 ∧ Odd t ∧ m=p*t^2) := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at hm
  | one =>
    constructor
    · exact fun _ => ⟨1,by decide,by decide⟩
    · simp
  | prime_pow_mul u p e hp hn he ih =>
    obtain ⟨hpe,hu⟩ := Nat.odd_mul.mp hm
    have hpo : Odd p := hp.odd_of_ne_two (by
      rintro rfl
      obtain ⟨e,rfl⟩:=Nat.exists_eq_succ_of_ne_zero he.ne'
      simp [pow_succ, Nat.odd_iff] at hpe)
    have hs := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime
      ((hp.coprime_iff_not_dvd.mpr hn).pow_left e)
    obtain ⟨sq,psq⟩:=ih hu
    have hpar := pow_sig_parity (e:=e) hp hpo
    have evenpow (h : e%2=0) : p^e=(p^(e/2))^2 := by
      rw [← pow_mul,show e/2*2=e by omega]
    have oddpow (h : e%2=1) : p^e=p*(p^(e/2))^2 := by
      rw [← pow_mul, ← pow_succ',show e/2*2+1=e by omega]
    rw [hs]
    constructor
    · intro h
      obtain ⟨ha,hb⟩:=Nat.odd_mul.mp h
      obtain ⟨v,hv,ev⟩:=sq hb
      have := Nat.odd_iff.mp ha
      exact ⟨p^(e/2)*v,hpo.pow.mul hv,by rw [evenpow (by omega),ev]; ring⟩
    · intro h
      rcases split_mod h with ⟨h2,ho⟩|⟨ho,h2⟩
      · have ee : e%2=1 := by omega
        have hd : p+1 ∣ sigma 1 (p^e) := by
          rw [sigma_one_apply_prime_pow hp, show e+1=2*(e/2)+2 by omega]
          exact paired p _
        have hpn : p%4=1 := by
          have modp := Nat.odd_iff.mp hpo
          by_contra! hbad
          have four : 4 ∣ p+1 := by omega
          have := four.trans hd
          omega
        obtain ⟨v,hv,ev⟩:=sq ho
        exact ⟨p,p^(e/2)*v,hp,hpn,hpo.pow.mul hv,by rw [oddpow ee,ev]; ring⟩
      · obtain ⟨r,v,hr,hr4,hv,ev⟩:=psq h2
        have := Nat.odd_iff.mp ho
        exact ⟨r,p^(e/2)*v,hr,hr4,hpo.pow.mul hv,by rw [evenpow (by omega),ev]; ring⟩

private theorem sigma_two (a : ℕ) : sigma 1 (2^a) = 2^(a+1)-1 := by
  simp [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (m:=2) (by decide)]

private theorem sigma_two_odd (a : ℕ) : Odd (sigma 1 (2^a)) := by
  rw [sigma_two, Nat.odd_iff, pow_succ]
  have : 0<2^a := pow_pos (by decide) _
  omega

theorem odd_sigma {k : ℕ} (hk : 0<k) (hs : Odd (sigma 1 k)) :
    ∃ t : ℕ, k=t^2 ∨ k=2*t^2 := by
  obtain ⟨a,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  rw [(isMultiplicative_sigma (k:=1)).map_mul_of_coprime
    ((Nat.coprime_two_left.mpr hm).pow_left a)] at hs
  obtain ⟨v,_,rfl⟩ := (odd_shapes m hm).1 (Nat.odd_mul.mp hs).2
  refine ⟨2^(a/2)*v,?_⟩
  rcases Nat.mod_two_eq_zero_or_one a with h|h
  · left
    rw [mul_pow,←pow_mul,show a/2*2=a by omega]
  · right
    rw [mul_pow,←pow_mul,←mul_assoc,←pow_succ',show a/2*2+1=a by omega]

private theorem two_divisors {p t : ℕ} (hp : p.Prime) (ht : Odd t) :
    (p+1)*t^2 ≤ sigma 1 (p*t^2) := by
  have ht0 : 0<t := by have:=Nat.odd_iff.mp ht; omega
  have pos : 0<p*t^2 := Nat.mul_pos hp.pos (pow_pos ht0 _)
  have neq : p*t^2 ≠ t^2 := ne_of_gt (by
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (pow_pos ht0 2))
  have sub : ({p*t^2,t^2} : Finset ℕ) ⊆ (p*t^2).divisors := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl,pos.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,pos.ne'⟩
  have H := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => i) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair neq] at H
  simpa [sigma_one_apply,add_mul] using H

theorem two_mod_four {k : ℕ} (hk : 0<k) (hs : sigma 1 k % 4 = 2) :
    ∃ a p t : ℕ, p.Prime ∧ p%4=1 ∧ Odd t ∧ k=2^a*p*t^2 ∧
      (2^(a+1)-1)*(p+1)*t^2 ≤ sigma 1 k := by
  obtain ⟨a,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  have H := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime
    ((Nat.coprime_two_left.mpr hm).pow_left a)
  rw [H] at hs ⊢
  have oddpart : sigma 1 m % 4 = 2 := by
    rcases split_mod hs with h|h
    · have := Nat.odd_iff.mp (sigma_two_odd a)
      omega
    · exact h.2
  obtain ⟨p,t,hp,hp4,ht,rfl⟩ := (odd_shapes m hm).2 oddpart
  refine ⟨a,p,t,hp,hp4,ht,by ring,?_⟩
  rw [sigma_two, mul_assoc]
  exact Nat.mul_le_mul_left _ (two_divisors hp ht)

end SigmaShapes


namespace Krizek
open OMA.S_oeis_a202275 ArithmeticFunction

theorem scaled_divisor_sum_le (d t : ℕ) (hd : 0 < d) (ht : 0 < t) :
    sigma 1 d * t ≤ sigma 1 (d*t) := by
  rw [sigma_one_apply, sigma_one_apply, Finset.sum_mul]
  let v := d.divisors.image (· * t)
  have hv : v ⊆ (d*t).divisors := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hi).1 _,(Nat.mul_pos hd ht).ne'⟩
  have he : ∑ x ∈ v, x = ∑ i ∈ d.divisors, i*t :=
    Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right ht h)
  rw [← he]
  exact Finset.sum_le_sum_of_subset hv

/-- Positive integers up to x that avoid every prime dividing H. -/
private def coprimeInputs (H x : ℕ) := (Finset.Icc 1 x).filter (fun t => t.Coprime H)

theorem countSigmaLe_divisor_classes (M n : ℕ) (hM : 0 < M) :
    countSigmaLe n ≤ ∑ g ∈ M.divisors, (coprimeInputs (M/g) (n/sigma 1 g)).card := by
  rw [← Finset.card_sigma]
  let f (k : ℕ) : Σ _ : ℕ, ℕ := ⟨k.gcd M,k/(k.gcd M)⟩
  apply Finset.card_le_card_of_injOn f
  · intro k hk
    obtain ⟨hkI,hσ⟩ := Finset.mem_filter.mp hk
    have hkpos := (Finset.mem_Icc.mp hkI).1
    let g := k.gcd M
    let t := k/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hkpos
    have hd : g ∣ k := Nat.gcd_dvd_left _ _
    have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd hkpos hd) hg
    have he : g*t=k := Nat.mul_div_cancel' hd
    have hσg : 0 < sigma 1 g := by
      rw [sigma_one_apply]
      exact hg.trans_le (Finset.single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_refl g,hg.ne'⟩))
    apply Finset.mem_sigma.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hM.ne'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht,(Nat.le_div_iff_mul_le hσg).mpr ?_⟩,
      Nat.coprime_div_gcd_div_gcd hg⟩⟩
    have h := scaled_divisor_sum_le g t hg ht
    rw [he] at h
    exact (Nat.mul_comm t (sigma 1 g) ▸ h).trans hσ
  · intro k _ l _ h
    have h' := congrArg (fun z : Σ _ : ℕ, ℕ => z.1*z.2) h
    simpa [f,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] using h'

end Krizek

namespace Krizek
open OMA.S_oeis_a202275 ArithmeticFunction

theorem coprimeInputs_sum (H x : ℕ) (hH : 0 < H) :
    ((coprimeInputs H x).card : ℤ) = ∑ d ∈ H.divisors, moebius d * ↑(x/d) := by
  have ioc : Finset.Icc 1 x = Finset.Ioc 0 x := by ext; simp [Nat.lt_iff_add_one_le]
  have indicator (t : ℕ) :
      (if t.Coprime H then 1 else 0 : ℤ) = ∑ d ∈ H.divisors, if d ∣ t then moebius d else 0 := by
    rw [← Finset.sum_filter]
    have filt : H.divisors.filter (· ∣ t) = (t.gcd H).divisors := by
      ext d
      simp only [Finset.mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
      have hne := Nat.gcd_ne_zero_right (m := t) hH.ne'
      have hH' := hH.ne'
      tauto
    rw [filt,←coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  have hsum (d : ℕ) :
      (∑ t ∈ Finset.Ioc 0 x, if d ∣ t then moebius d else 0) = moebius d * ↑(x/d) := by
    rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div]
    simp [mul_comm]
  unfold coprimeInputs
  rw [ioc,← Finset.sum_boole]
  simp_rw [indicator]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => hsum d

private def inputCoeff (M : ℕ) : ℚ :=
  ∑ g ∈ M.divisors, ∑ d ∈ (M/g).divisors, (moebius d : ℚ) / ((sigma 1 g : ℚ)*d)

private def inputSlack (M : ℕ) : ℚ :=
  ∑ g ∈ M.divisors, ∑ d ∈ (M/g).divisors, max (-(moebius d : ℚ)) 0

private theorem floor_term (n s d : ℕ) (hs : 0 < s) (hd : 0 < d) :
    (moebius d : ℚ) * ↑(n/s/d) ≤ (moebius d : ℚ) / ((s:ℚ)*d) * n + max (-(moebius d : ℚ)) 0 := by
  rw [Nat.div_div_eq_div_mul]
  let a := s*d
  have ha : 0 < a := Nat.mul_pos hs hd
  have ha' : 0 < (a:ℚ) := by exact_mod_cast ha
  have hfloor : (n/a : ℕ)*a ≤ n := Nat.div_mul_le_self _ _
  have rem := Nat.mod_lt n ha
  have eq := Nat.div_add_mod n a
  have hceil : n ≤ (n/a+1)*a := by rw [Nat.add_mul]; nlinarith [Nat.mul_comm a (n/a)]
  have u : (↑(n/a):ℚ) ≤ (n:ℚ)/a := (le_div_iff₀ ha').mpr (by exact_mod_cast hfloor)
  have l : (n:ℚ)/a ≤ (↑(n/a):ℚ) + 1 := (div_le_iff₀ ha').mpr (by exact_mod_cast hceil)
  have id : (moebius d : ℚ) / ((s:ℚ)*d) * n = (moebius d : ℚ) * (n/a) := by
    dsimp [a]
    push_cast
    ring
  rw [id]
  by_cases h : 0 ≤ (moebius d : ℚ)
  · rw [max_eq_right (by linarith), add_zero]
    exact mul_le_mul_of_nonneg_left u h
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_le_mul_of_nonpos_left l (le_of_not_ge h)]

theorem countSigmaLe_coeff (M n : ℕ) (hM : 0 < M) :
    (countSigmaLe n : ℚ) ≤ inputCoeff M * n + inputSlack M := by
  have h := countSigmaLe_divisor_classes M n hM
  have h' : (countSigmaLe n : ℚ) ≤ ∑ g ∈ M.divisors, ((coprimeInputs (M/g) (n/sigma 1 g)).card:ℚ) := by exact_mod_cast h
  apply h'.trans
  unfold inputCoeff inputSlack
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g hg
  have hp : 0 < g := Nat.pos_of_mem_divisors hg
  have hq : 0 < M/g := Nat.div_pos (Nat.le_of_dvd hM (Nat.mem_divisors.mp hg).1) hp
  have hσg : 0 < sigma 1 g := by
    rw [sigma_one_apply]
    exact hp.trans_le (Finset.single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl g,hp.ne'⟩))
  have hcount := coprimeInputs_sum (M/g) (n/sigma 1 g) hq
  have hc : ((coprimeInputs (M/g) (n/sigma 1 g)).card : ℚ) =
      ∑ d ∈ (M/g).divisors, (moebius d : ℚ) * ↑(n/sigma 1 g/d) := by simpa only [Int.cast_natCast, Int.cast_sum,Int.cast_mul] using congrArg (fun z : ℤ => (z : ℚ)) hcount
  rw [hc,Finset.sum_mul,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d hd => floor_term _ _ _ hσg (Nat.pos_of_mem_divisors hd)

end Krizek

namespace Krizek
open OMA.S_oeis_a202275 ArithmeticFunction

private def invSigma : ArithmeticFunction ℚ :=
  ⟨fun k => (sigma 1 k : ℚ)⁻¹, by simp⟩

private def mobRatio : ArithmeticFunction ℚ :=
  ⟨fun k => (moebius k : ℚ)/k, by simp⟩

private def absMob : ArithmeticFunction ℚ :=
  ⟨fun k => |(moebius k : ℚ)|, by simp⟩

private def coeffAF : ArithmeticFunction ℚ := invSigma * (mobRatio * ↑zeta)
private def massAF : ArithmeticFunction ℚ := ↑zeta * (absMob * ↑zeta)

theorem coeffAF_mult : coeffAF.IsMultiplicative := by
  have h : invSigma.IsMultiplicative := by
    constructor
    · change (sigma 1 1 : ℚ)⁻¹ = 1
      simp [isMultiplicative_sigma.map_one]
    · intro a b hab
      change (sigma 1 (a*b) : ℚ)⁻¹ = (sigma 1 a : ℚ)⁻¹ * (sigma 1 b : ℚ)⁻¹
      rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.cast_mul, mul_inv]
  have m : mobRatio.IsMultiplicative := by
    constructor
    · change (moebius 1 : ℚ)/(1:ℕ) = 1
      simp
    · intro a b hab
      change (moebius (a*b) : ℚ)/(a*b:ℕ) = (moebius a : ℚ)/a * ((moebius b : ℚ)/b)
      rw [isMultiplicative_moebius.map_mul_of_coprime hab,Int.cast_mul,Nat.cast_mul]
      ring
  exact h.mul (m.mul isMultiplicative_zeta.natCast)

theorem massAF_mult : massAF.IsMultiplicative := by
  have a : absMob.IsMultiplicative := by
    constructor
    · change |(moebius 1 : ℚ)| = 1
      simp
    · intro a b hab
      change |(moebius (a*b) : ℚ)| = |(moebius a : ℚ)| * |(moebius b : ℚ)|
      rw [isMultiplicative_moebius.map_mul_of_coprime hab,Int.cast_mul,abs_mul]
  exact isMultiplicative_zeta.natCast.mul (a.mul isMultiplicative_zeta.natCast)

theorem inputCoeff_eq (M : ℕ) : inputCoeff M = coeffAF M := by
  unfold inputCoeff coeffAF
  rw [mul_apply, Nat.sum_divisorsAntidiagonal fun g h => invSigma g * (mobRatio*↑zeta) h]
  apply Finset.sum_congr rfl
  intro g _
  rw [coe_mul_zeta_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  change (moebius d : ℚ) / ((sigma 1 g : ℚ)*d) = (sigma 1 g : ℚ)⁻¹ * ((moebius d : ℚ)/d)
  ring

theorem inputSlack_exact (M : ℕ) (hM : 0 < M) : massAF M - 2*inputSlack M = 1 := by
  have one : (↑zeta * ((↑moebius : ArithmeticFunction ℚ) * ↑zeta)) M = 1 := by
    rw [coe_moebius_mul_coe_zeta,mul_one,natCoe_apply,zeta_apply_ne hM.ne',Nat.cast_one]
  rw [← one]
  unfold inputSlack massAF
  rw [mul_apply,Nat.sum_divisorsAntidiagonal fun g h => (↑zeta : ArithmeticFunction ℚ) g * (absMob*↑zeta) h,
      mul_apply,Nat.sum_divisorsAntidiagonal fun g h => (↑zeta : ArithmeticFunction ℚ) g * ((↑moebius : ArithmeticFunction ℚ)*↑zeta) h,
      Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g hg
  rw [natCoe_apply,zeta_apply_ne (Nat.pos_of_mem_divisors hg).ne',Nat.cast_one,one_mul,one_mul,
    coe_mul_zeta_apply,coe_mul_zeta_apply,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  change |(moebius d : ℚ)| - 2*max (-(moebius d : ℚ)) 0 = (moebius d : ℚ)
  cases le_total 0 (moebius d : ℚ) with
  | inl h => rw [abs_of_nonneg h,max_eq_right (by linarith)]; ring
  | inr h => rw [abs_of_nonpos h,max_eq_left (by linarith)]; ring

private theorem split7 (F : ArithmeticFunction ℚ) (h : F.IsMultiplicative) :
    F 183783600 = F 16 * F 27 * F 25 * F 7 * F 11 * F 13 * F 17 := by
  change F (16*27*25*7*11*13*17) = _
  repeat rw [h.map_mul_of_coprime (by decide : Nat.gcd _ _ = 1)]

set_option maxRecDepth 8192 in
private theorem coeff_parts :
    coeffAF 16 * coeffAF 27 * coeffAF 25 * coeffAF 7 *
      coeffAF 11 * coeffAF 13 * coeffAF 17 = 33482176791503/49092836607360 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem mass_parts :
    massAF 16 * massAF 27 * massAF 25 * massAF 7 *
      massAF 11 * massAF 13 * massAF 17 = 25515 := by
  decide +kernel

theorem countSigmaLe_bound (n : ℕ) :
    (countSigmaLe n : ℚ) ≤ (33482176791503/49092836607360)*n + 12757 := by
  have h := countSigmaLe_coeff 183783600 n (by decide)
  rw [inputCoeff_eq,split7 _ coeffAF_mult,coeff_parts] at h
  have he := inputSlack_exact 183783600 (by decide)
  rw [split7 _ massAF_mult,mass_parts] at he
  linarith

theorem input_tail {n : ℕ} (hn : 300000000 ≤ n) : 1000000*countSigmaLe n ≤ 682061*n := by
  have he := countSigmaLe_bound n
  have hq : (300000000 : ℚ) ≤ n := by exact_mod_cast hn
  have out : (1000000 : ℚ)*countSigmaLe n ≤ 682061*n := by linarith
  exact_mod_cast out

end Krizek

namespace Krizek
open OMA.S_oeis_a202275 ArithmeticFunction
open scoped Classical

/-- Possible inputs whose unique odd prime to an odd power is 1 modulo 4. -/
private noncomputable def candidates (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun k => ∃ a p t : ℕ,
    Nat.Prime p ∧ p%4=1 ∧ Odd t ∧ k=2^a*p*t^2 ∧ (2^(a+1)-1)*(p+1)*t^2≤n

theorem residue_count {n : ℕ}
    (shape : ∀ k : ℕ, 0<k → sigma 1 k%4=2 → ∃ a p t : ℕ, Nat.Prime p ∧ p%4=1 ∧
      Odd t ∧ k=2^a*p*t^2 ∧ (2^(a+1)-1)*(p+1)*t^2 ≤ sigma 1 k) :
    ((values n).filter (fun y => y%4=2)).card ≤ (candidates n).card := by
  classical
  have sub : ((values n).filter (fun y => y%4=2)) ⊆ (candidates n).image (sigma 1) := by
    intro y hy
    obtain ⟨yv,mod⟩ := Finset.mem_filter.mp hy
    obtain ⟨ub,k,hk,rfl⟩ := mem_values.mp yv
    obtain ⟨a,p,t,hp,rem,ho,eq,isle⟩ := shape k hk mod
    exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hk,(self_le_sigma k hk).trans ub⟩,a,p,t,hp,rem,ho,eq,isle.trans ub⟩,rfl⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem tail_upper {n : ℕ} (big : 300000000≤n)
    (inputs : 1000000*countSigmaLe n ≤ 682061*n)
    (odd : ((values n).filter Odd).card ≤ 2*n.sqrt)
    (res : ((values n).filter (fun y => y%4=2)).card ≤ (candidates n).card)
    (count : 10000*(candidates n).card ≤ 667*n) : a n<0 := by
  let odds := (values n).filter Odd
  let four := (values n).filter (fun y => 4∣y)
  let two := (values n).filter (fun y => y%4=2)
  have incl : values n ⊆ odds∪four∪two := by
    intro y hy
    by_cases ho : Odd y
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy,ho⟩))
    by_cases hf : 4∣y
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy,hf⟩))
    have rem : y%4=2 := by rw [Nat.odd_iff] at ho; omega
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy,rem⟩)
  have all : (values n).card ≤ odds.card+four.card+two.card :=
    (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have small := @four_count n
  have bound : 16000≤n.sqrt := Nat.le_sqrt.mpr (by omega)
  have square := Nat.sqrt_le n
  have sr : 16000*n.sqrt≤n :=
    (Nat.mul_le_mul_right n.sqrt bound).trans (by simpa [pow_two] using square)
  change odds.card ≤ _ at odd
  change two.card ≤ _ at res
  change four.card ≤ _ at small
  rw [value_identity]
  omega
end Krizek

namespace Krizek
open OMA.S_oeis_a202275 ArithmeticFunction Finset
private def admissiblePrimes (x : ℕ) :=
  (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
private def oddRoots (n : ℕ) := (Finset.Icc 1 n.sqrt).filter Odd
private def pairSum (n : ℕ) :=
  ∑ a ∈ Finset.range (n.log2+1), ∑ t ∈ oddRoots n,
    (admissiblePrimes (n/((2^(a+1)-1)*t^2))).card

theorem candidates_le_pairs (n : ℕ) : (candidates n).card ≤ pairSum n := by
  classical
  let A := Finset.range (n.log2+1)
  let T := oddRoots n
  let S (a t : ℕ) := (admissiblePrimes (n/((2^(a+1)-1)*t^2))).image
    (fun p => 2^a*p*t^2)
  have enclosed : candidates n ⊆ A.biUnion (fun a => T.biUnion (S a)) := by
    intro k hk
    obtain ⟨hkn,a,p,t,hp,hm,ho,eq,upper⟩ := Finset.mem_filter.mp hk
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hkn
    have ht : 1≤t := Nat.pos_of_ne_zero (by rintro rfl; simp at ho)
    have hpow : 1≤2^a := Nat.one_le_pow _ _ (by decide)
    have htp : 1≤t^2 := Nat.one_le_pow _ _ ht
    have hap : 1≤2^a*p := Nat.mul_pos hpow hp.pos
    have exp : 2^a ≤ k := eq ▸ (Nat.le_mul_of_pos_right _ hp.pos).trans
      (Nat.le_mul_of_pos_right _ htp)
    have rt : t^2 ≤ k := eq ▸ Nat.le_mul_of_pos_left _ hap
    have ha : a ∈ A := Finset.mem_range.mpr (by
      have := (Nat.le_log2 (by omega : n≠0)).mpr (exp.trans hi)
      omega)
    have hrt : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨ht,Nat.le_sqrt.mpr (by simpa [pow_two] using rt.trans hi)⟩,ho⟩
    have hd : 0 < (2^(a+1)-1)*t^2 := Nat.mul_pos (by
      rw [pow_succ]; omega) htp
    have pbound : p ≤ n/((2^(a+1)-1)*t^2) := (Nat.le_div_iff_mul_le hd).mpr (by
      calc
        p*((2^(a+1)-1)*t^2) = ((2^(a+1)-1)*p)*t^2 := by ring
        _ ≤ ((2^(a+1)-1)*(p+1))*t^2 := by gcongr; omega
        _ ≤ n := upper)
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_biUnion.mpr ⟨t,hrt,
      Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,pbound⟩,hp,hm⟩,eq.symm⟩⟩⟩
  refine (Finset.card_le_card enclosed).trans (Finset.card_biUnion_le.trans ?_)
  apply Finset.sum_le_sum
  intro a _
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun t _ => Finset.card_image_le))
end Krizek


namespace Krizek.Weight
open Finset

private def piOne (z : ℕ) := ((Icc 1 z).filter fun p => Nat.Prime p ∧ p % 4 = 1).card

/-- The upper half of Bennett–Martin–O’Bryant–Rechnitzer Corollary 1.6 at q=4. -/
private def prime_bound : Prop := ∀ z : ℕ, 800≤z →
    (piOne z : ℝ) ≤ z/(2*Real.log z)*(1+5/(2*Real.log z))

private def ratio_bound : Prop := ∀ z e : ℕ, 800≤z → 0<e → 2^e≤z →
    19044*e^2*piOne z ≤ (13800*e+50000)*z

private theorem rationalize (hb : prime_bound) : ratio_bound := by
  intro z e hz he hd
  have rz : 0<(z:ℝ) := by exact_mod_cast (show 0<z by omega)
  have re : 0<(e:ℝ) := by exact_mod_cast he
  have powle : (2:ℝ)^e ≤ z := by exact_mod_cast hd
  have logle := Real.log_le_log (by positivity : (0:ℝ)<2^e) powle
  rw [Real.log_pow] at logle
  have two := Real.log_two_gt_d9
  have low : 0 < (69:ℝ)/100*e := by positivity
  have comp : (69:ℝ)/100*e ≤ Real.log z := by
    nlinarith [mul_nonneg re.le (show (0:ℝ) ≤ Real.log 2 - 69/100 by linarith)]
  have inv := one_div_le_one_div_of_le (show 0 < 2*((69:ℝ)/100*e) by positivity)
    (show 2*((69:ℝ)/100*e)≤2*Real.log z by linarith)
  have cur := hb z hz
  have mono : (z:ℝ)/(2*Real.log z)*(1+5/(2*Real.log z)) ≤
        z/(2*((69:ℝ)/100*e))*(1+5/(2*((69:ℝ)/100*e))) := by
    have logpos : 0 < Real.log z := low.trans_le comp
    apply mul_le_mul
    · simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left inv rz.le
    · simpa [div_eq_mul_inv] using add_le_add_left (mul_le_mul_of_nonneg_left inv (by norm_num : (0:ℝ)≤5)) 1
    · positivity
    · positivity
  have H:=cur.trans mono
  field_simp at H
  exact_mod_cast (show (19044:ℝ)*e^2*piOne z ≤ (13800*e+50000)*z by
    nlinarith)

private theorem piFour (z : ℕ) : 4*piOne z≤z := by
  have s : piOne z≤(Icc 1 (z/4)).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ => p/4)
    · intro p hp
      obtain ⟨hi,pr,hm⟩:=Finset.mem_filter.mp hp
      have hz := (Finset.mem_Icc.mp hi).2
      have := pr.two_le
      change p/4 ∈ Icc 1 (z/4)
      exact Finset.mem_Icc.mpr ⟨by omega,Nat.div_le_div_right hz⟩
    · intro p hp q hq eq
      have a:=(Finset.mem_filter.mp hp).2.2
      have b:=(Finset.mem_filter.mp hq).2.2
      dsimp at eq
      omega
  rw [Nat.card_Icc] at s
  omega

private def divisor (a t : ℕ) := (2^(a+1)-1)*t^2
private def numerator (z : ℕ) := if 800≤z then 13800*z.log2+50000 else 1
private def denominator (z : ℕ) := if 800≤z then 19044*z.log2^2 else 4
private def weight (a t : ℕ) :=
  let d := divisor a t
  let z := 300000000/d
  1000000000*numerator z/(denominator z*d)+1

private theorem denominator_pos (z : ℕ) : 0<denominator z := by
  unfold denominator
  split
  next hz =>
    have h : 1 ≤ z.log2 := (Nat.le_log2 (show z≠0 by omega)).mpr (by norm_num;omega)
    positivity
  next => decide

private theorem divisor_dominates (a t : ℕ) : 2^a*t^2≤divisor a t := by
  apply Nat.mul_le_mul_right
  rw [pow_succ]
  have : 0<2^a := pow_pos (by decide) _
  omega

private theorem prefix_weight (hb : ratio_bound) {n a t : ℕ} (hn : 300000000≤n)
    (ht : 0<t) : (piOne (n/divisor a t) : ℝ) ≤ n/1000000000*(weight a t) := by
  let d := divisor a t
  let z := 300000000/d
  let x := n/d
  have hd : 0<d := (Nat.mul_pos (pow_pos (by decide) _) (pow_pos ht 2)).trans_le (divisor_dominates a t)
  have zx : z≤x := Nat.div_le_div_right hn
  have num : denominator z*piOne x ≤ numerator z*x := by
    unfold denominator numerator
    by_cases hz : 800≤z
    · simp only [if_pos hz]
      have he : 1≤z.log2 := (Nat.le_log2 (show z≠0 by omega)).mpr (by norm_num;omega)
      exact hb x z.log2 (hz.trans zx) he ((Nat.log2_self_le (by omega)).trans zx)
    · simpa [if_neg hz] using piFour x
  have pd := denominator_pos z
  have ceil := (Nat.lt_mul_div_succ (1000000000*numerator z) (Nat.mul_pos pd hd)).le
  change 1000000000*numerator z ≤ denominator z*d*weight a t at ceil
  have cut : x*d≤n := Nat.div_mul_le_self _ _
  have lhs : 1000000000*(piOne x) * (denominator z*d) ≤ n*(weight a t)*(denominator z*d) := by
    calc
      _ = 1000000000*(denominator z*piOne x)*d := by ring
      _ ≤ 1000000000*(numerator z*x)*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ num)
      _ = (1000000000*numerator z)*(x*d) := by ring
      _ ≤ (denominator z*d*weight a t)*n := Nat.mul_le_mul ceil cut
      _ = _ := by ring
  have fin : 1000000000*piOne x ≤ n*weight a t :=
    Nat.le_of_mul_le_mul_right lhs (Nat.mul_pos pd hd)
  have finR : (1000000000:ℝ)*piOne x ≤ n*weight a t := by exact_mod_cast fin
  change (piOne x : ℝ) ≤ _
  linarith

private def rootSet (n : ℕ) := (Icc 1 n).filter Odd

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem finite_core :
    (∑ a ∈ range 13, ∑ t ∈ rootSet 301, weight a t) = 64567371 := by decide +kernel



private noncomputable def geomW (a : ℕ) : ℝ := (1/2)^a
private noncomputable def squareW (t : ℕ) : ℝ := 1/(t:ℝ)^2

private theorem geom_range (b k : ℕ) :
    (∑ a ∈ range k, geomW (b+a)) + 2*geomW (b+k) = 2*geomW b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,show b+(k+1)=(b+k)+1 by omega]
    unfold geomW at *
    rw [pow_succ]
    linarith

private theorem geom_set (S : Finset ℕ) (b u : ℕ) (h : ∀ a ∈ S, b≤a ∧ a<u) :
    (∑ a ∈ S,geomW a) ≤ 2*geomW b := by
  have H := Finset.sum_le_sum_of_subset_of_nonneg (f:=geomW)
    (show S ⊆ Ico b u from fun a ha => mem_Ico.mpr (h a ha))
    (fun a _ _ => by unfold geomW; positivity)
  rw [sum_Ico_eq_sum_range] at H
  have eq := geom_range b (u-b)
  have pos : 0 ≤ geomW (b+(u-b)) := by unfold geomW; positivity
  linarith

private theorem square_range (b k : ℕ) (hb : 2≤b) :
    (∑ t ∈ range k, squareW (b+t)) + 1/((b:ℝ)+k-1) ≤ 1/((b:ℝ)-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast
    let y : ℝ := (b:ℝ)+k
    have b2 : (2:ℝ)≤b := by exact_mod_cast hb
    have hy : 1<y := by dsimp [y]; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have step : 1/y^2 + 1/y ≤ 1/(y-1) := by
      rw [le_div_iff₀ (by linarith : 0<y-1)]
      have pos : 0<y := by linarith
      field_simp
      nlinarith
    have wy : squareW (b+k) = 1/y^2 := by simp [squareW,y]
    rw [wy]
    rw [show (b:ℝ)+((k:ℝ)+1)-1=y by dsimp [y];ring]
    change (∑ t ∈ range k, squareW (b+t)) + 1/(y-1) ≤ _ at ih
    linarith

private theorem square_set (S : Finset ℕ) (b u : ℕ) (hb : 2≤b)
    (h : ∀ t ∈ S, b≤t ∧ t<u) :
    (∑ t ∈ S,squareW t)≤1/((b:ℝ)-1) := by
  have H := Finset.sum_le_sum_of_subset_of_nonneg (f:=squareW)
    (show S ⊆ Ico b u from fun t ht => mem_Ico.mpr (h t ht))
    (fun t _ _ => by unfold squareW; positivity)
  rw [sum_Ico_eq_sum_range] at H
  have eq := square_range b (u-b) hb
  have den : 0 < (b:ℝ)+(u-b:ℕ)-1 := by
    have : (2:ℝ)≤b := by exact_mod_cast hb
    linarith [Nat.cast_nonneg (α:=ℝ) (u-b)]
  have := (one_div_pos.mpr den).le
  linarith

private theorem square_full (S : Finset ℕ) (u : ℕ) (hf : ∀ t∈S, 0<t ∧ t<u) :
    (∑ t∈S,squareW t)≤2 := by
  have big := square_set (S.erase 1) 2 u (by decide) (by
    intro t ht
    obtain ⟨ne,ins⟩:=mem_erase.mp ht
    have := hf t ins
    omega)
  norm_num at big
  by_cases one : 1∈S
  · have eq := Finset.sum_erase_add (s:=S) squareW one
    have : squareW 1=1 := by norm_num [squareW]
    linarith
  · rw [Finset.erase_eq_of_notMem one] at big
    linarith


private theorem rough_point (n a t : ℕ) (ht : 0<t) :
    (piOne (n/divisor a t) : ℝ) ≤ n/4*geomW a*squareW t := by
  let p := piOne (n/divisor a t)
  have H : 4*p*(2^a*t^2) ≤ n := (Nat.mul_le_mul (piFour _) (divisor_dominates a t)).trans
    (Nat.div_mul_le_self _ _)
  have hr : (4:ℝ)*p*((2:ℝ)^a*(t:ℝ)^2)≤n := by exact_mod_cast H
  have tp : (0:ℝ)<t := by exact_mod_cast ht
  change (p:ℝ)≤_
  unfold geomW squareW
  rw [div_pow,one_pow]
  field_simp
  nlinarith

private theorem rough_rectangle (n : ℕ) (S T : Finset ℕ) (ht : ∀ t ∈ T,0<t) :
    (∑ a ∈ S, ∑ t ∈ T, (piOne (n/divisor a t):ℝ)) ≤
      n/4*(∑ a ∈ S,geomW a)*(∑ t∈T,squareW t) := by
  calc
    _ ≤ ∑ a ∈ S,∑ t∈T,n/4*geomW a*squareW t :=
      sum_le_sum fun a _ => sum_le_sum fun t tt => rough_point n a t (ht t tt)
    _ = ∑ a∈S,(n:ℝ)/4*geomW a*(∑ t∈T,squareW t) := by simp only [mul_sum]
    _ = _ := by rw [←sum_mul,←mul_sum]

private theorem core_rectangle (hb : ratio_bound) (n : ℕ) (hn : 300000000≤n) (S T : Finset ℕ)
    (ha : S ⊆ range 13) (ht : T ⊆ rootSet 301) :
    (∑ a ∈ S, ∑ t ∈ T, (piOne (n/divisor a t):ℝ)) ≤ n/1000000000*64567371 := by
  have sm : (∑ a∈S,∑ t∈T, weight a t) ≤ ∑ a∈range 13,∑ t∈rootSet 301,weight a t := by
    refine (sum_le_sum (fun a (_ : a∈S) => sum_le_sum_of_subset_of_nonneg (f:=weight a) ht
      (fun _ _ _ => Nat.zero_le _))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => Nat.zero_le _)
  rw [finite_core] at sm
  calc
    _ ≤ ∑ a∈S,∑ t∈T,(n:ℝ)/1000000000*(weight a t : ℝ) :=
      sum_le_sum fun a _ => sum_le_sum fun t tt => prefix_weight hb hn ((mem_Icc.mp (mem_filter.mp (ht tt)).1).1)
    _ = (n:ℝ)/1000000000*(∑ a∈S,∑ t∈T,(weight a t : ℝ)) := by simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast sm) (by positivity)

/-- The progression bound implies the exact weighted estimate in the registered reduction. -/
theorem weighted_bound (hb : prime_bound) (n : ℕ) (hn : 300000000≤n) :
    10000 * (∑ a ∈ range (n.log2+1), ∑ t ∈ (Icc 1 n.sqrt).filter Odd,
      ((Icc 1 (n/((2^(a+1)-1)*t^2))).filter (fun p => Nat.Prime p ∧ p%4=1)).card) ≤ 667*n := by
  let A:=range (n.log2+1)
  let T:=rootSet n.sqrt
  let S:=A.filter (fun a => a<13)
  let G:=A.filter (fun a => ¬a<13)
  let U:=T.filter (fun t => t≤301)
  let V:=T.filter (fun t => ¬t≤301)
  let P:=fun a t => (piOne (n/divisor a t):ℝ)
  have aLimit {a} (h:a∈A) : a<n.log2+1 := mem_range.mp h
  have tLimit {t} (h:t∈T) : 0<t ∧ t<n.sqrt+1 := by
    obtain ⟨lo,hi⟩:=mem_Icc.mp (mem_filter.mp h).1
    omega
  have core := core_rectangle (rationalize hb) n hn S U
    (fun a h => mem_range.mpr (mem_filter.mp h).2)
    (fun t h => mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(tLimit (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩,(mem_filter.mp (mem_filter.mp h).1).2⟩)
  have halfsum := geom_set S 0 (n.log2+1) (fun a ha => ⟨Nat.zero_le _,aLimit (mem_filter.mp ha).1⟩)
  have geomtail := geom_set G 13 (n.log2+1) (fun a ha =>
    ⟨Nat.le_of_not_gt (mem_filter.mp ha).2,aLimit (mem_filter.mp ha).1⟩)
  have squares := square_full T (n.sqrt+1) (fun _ h => tLimit h)
  have sqtail := square_set V 302 (n.sqrt+1) (by decide) (fun t ht => by
    have bounds:=tLimit (mem_filter.mp ht).1
    have small:=(mem_filter.mp ht).2
    exact ⟨by omega,bounds.2⟩)
  norm_num [geomW] at halfsum geomtail
  norm_num at sqtail
  have left := rough_rectangle n G T (fun _ h => (tLimit h).1)
  have right := rough_rectangle n S V (fun _ h => (tLimit (mem_filter.mp h).1).1)
  have gnon (s : Finset ℕ) : 0≤∑ a∈s,geomW a := sum_nonneg (fun a _ => by unfold geomW;positivity)
  have snon (s : Finset ℕ) : 0≤∑ t∈s,squareW t := sum_nonneg (fun t _ => by unfold squareW;positivity)
  have lmax : (∑ a∈G,∑ t∈T,P a t) ≤ (n:ℝ)/4*(1/4096)*2 := left.trans (by
    apply mul_le_mul _ squares (snon _) (by positivity)
    exact mul_le_mul_of_nonneg_left geomtail (by positivity))
  have rmax : (∑ a∈S,∑ t∈V,P a t) ≤ (n:ℝ)/4*2*(1/301) := right.trans (by
    apply mul_le_mul _ sqtail (snon _) (by positivity)
    exact mul_le_mul_of_nonneg_left halfsum (by positivity))
  have row (a : ℕ) : (∑ t∈U,P a t)+(∑ t∈V,P a t)=∑ t∈T,P a t :=
    sum_filter_add_sum_filter_not T _ _
  have partition : (∑ a∈S,∑ t∈U,P a t)+(∑ a∈S,∑ t∈V,P a t)+(∑ a∈G,∑ t∈T,P a t)
      =∑ a∈A,∑ t∈T,P a t := by
    rw [←sum_add_distrib]
    simp_rw [row]
    exact sum_filter_add_sum_filter_not A _ _
  change (∑ a∈S,∑ t∈U,P a t) ≤ _ at core
  have answer : (10000:ℝ)*(∑ a∈A,∑ t∈T,P a t) ≤ 667*n := by
    rw [←partition]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  change 10000*(∑ a∈A,∑ t∈T,piOne (n/divisor a t))≤667*n
  dsimp only [P] at answer
  exact_mod_cast answer

end Krizek.Weight

namespace Krizek
open OMA.S_oeis_a202275 ArithmeticFunction

private theorem total_mono {n m : ℕ} (h : n ≤ m) :
    countSigmaLe n + (values n).card ≤ countSigmaLe m + (values m).card := by
  apply Nat.add_le_add
  · apply Finset.card_le_card
    intro k hk
    obtain ⟨hk,ub⟩ := Finset.mem_filter.mp hk
    obtain ⟨lb,top⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lb,top.trans h⟩,ub.trans h⟩
  · apply Finset.card_le_card
    intro y hy
    exact mem_values.mpr ⟨(mem_values.mp hy).1.trans h,(mem_values.mp hy).2⟩

/-- Cover the finite interval by blocks of width 2^k, with 64 blocks per octave. -/
theorem grid_negative
    (check : ∀ k b : ℕ, 4≤k → k≤22 → 64≤b → b<128 → b*2^k<300000000 →
      let u := min 299999999 ((b+1)*2^k-1)
      countSigmaLe u + (values u).card < b*2^k)
    {n : ℕ} (lo : 1024≤n) (hi : n<300000000) : a n<0 := by
  have hn : n ≠ 0 := by omega
  have lower : 10 ≤ n.log2 := (Nat.le_log2 hn).mpr lo
  have upper : n.log2 < 29 := (Nat.log2_lt hn).mpr (by omega)
  let k := n.log2-6
  have hk : 4≤k ∧ k≤22 := by dsimp [k]; omega
  have exp : n.log2=k+6 := by dsimp [k]; omega
  let m := 2^k
  have mp : 0 < m := by dsimp [m]; positivity
  have hlow := Nat.log2_self_le hn
  have htop := Nat.lt_log2_self (n:=n)
  rw [exp,pow_add] at hlow
  rw [exp,Nat.add_assoc,pow_add] at htop
  change m*64 ≤ n at hlow
  change n < m*128 at htop
  let b := n/m
  have bl : 64≤b := (Nat.le_div_iff_mul_le mp).mpr (by simpa [Nat.mul_comm] using hlow)
  have bu : b<128 := (Nat.div_lt_iff_lt_mul mp).mpr (by simpa [Nat.mul_comm] using htop)
  have nl : b*m≤n := Nat.div_mul_le_self _ _
  have nu : n<(b+1)*m := (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self b)
  have h := check k b hk.1 hk.2 bl bu (nl.trans_lt hi)
  have hu : n ≤ min 299999999 ((b+1)*m-1) := by omega
  have hmono := total_mono hu
  change countSigmaLe (min 299999999 ((b+1)*m-1)) + (values (min 299999999 ((b+1)*m-1))).card < b*m at h
  rw [value_identity]
  omega

theorem large_negative {n : ℕ} (big : 300000000≤n)
    (inputs : 1000000*countSigmaLe n ≤ 682061*n)
    (count : 10000*(candidates n).card ≤ 667*n) : a n<0 := by
  exact tail_upper big inputs (odd_count (fun _ hk hs => SigmaShapes.odd_sigma hk hs))
    (residue_count (fun _ hk hs => SigmaShapes.two_mod_four hk hs)) count

end Krizek

namespace Krizek
open OMA.S_oeis_a202275 ArithmeticFunction

-- Divisor sums in input order, certified below by prime factorization.
private def sigmaPrefix : List ℕ := [
  1, 3, 4, 7, 6, 12, 8, 15, 13, 18, 12, 28, 14, 24, 24, 31, 18, 39,
  20, 42, 32, 36, 24, 60, 31, 42, 40, 56, 30, 72, 32, 63, 48, 54, 48, 91,
  38, 60, 56, 90, 42, 96, 44, 84, 78, 72, 48, 124, 57, 93, 72, 98, 54, 120,
  72, 120, 80, 90, 60, 168, 62, 96, 104, 127, 84, 144, 68, 126, 96, 144, 72, 195,
  74, 114, 124, 140, 96, 168, 80, 186, 121, 126, 84, 224, 108, 132, 120, 180, 90, 234,
  112, 168, 128, 144, 120, 252, 98, 171, 156, 217, 102, 216, 104, 210, 192, 162, 108, 280,
  110, 216, 152, 248, 114, 240, 144, 210, 182, 180, 144, 360, 133, 186, 168, 224, 156, 312,
  128, 255, 176, 252, 132, 336, 160, 204, 240, 270, 138, 288, 140, 336, 192, 216, 168, 403,
  180, 222, 228, 266, 150, 372, 152, 300, 234, 288, 192, 392, 158, 240, 216, 378, 192, 363,
  164, 294, 288, 252, 168, 480, 183, 324, 260, 308, 174, 360, 248, 372, 240, 270, 180, 546,
  182, 336, 248, 360, 228, 384, 216, 336, 320, 360, 192, 508, 194, 294, 336, 399, 198, 468,
  200, 465, 272, 306, 240, 504, 252, 312, 312, 434, 240, 576, 212, 378, 288, 324, 264, 600,
  256, 330, 296, 504, 252, 456, 224, 504, 403, 342, 228, 560, 230, 432, 384, 450, 234, 546,
  288, 420, 320, 432, 240, 744, 242, 399, 364, 434, 342, 504, 280, 480, 336, 468, 252, 728,
  288, 384, 432, 511, 258, 528, 304, 588, 390, 396, 264, 720, 324, 480, 360, 476, 270, 720,
  272, 558, 448, 414, 372, 672, 278, 420, 416, 720, 282, 576, 284, 504, 480, 504, 336, 819,
  307, 540, 392, 518, 294, 684, 360, 570, 480, 450, 336, 868, 352, 456, 408, 620, 372, 702,
  308, 672, 416, 576, 312, 840, 314, 474, 624, 560, 318, 648, 360, 762, 432, 576, 360, 847,
  434, 492, 440, 630, 384, 864, 332, 588, 494, 504, 408, 992, 338, 549, 456, 756, 384, 780,
  400, 660, 576, 522, 348, 840, 350, 744, 560, 756, 354, 720, 432, 630, 576, 540, 360, 1170,
  381, 546, 532, 784, 444, 744, 368, 744, 546, 684, 432, 896, 374, 648, 624, 720, 420, 960,
  380, 840, 512, 576, 384, 1020, 576, 582, 572, 686, 390, 1008, 432, 855, 528, 594, 480, 1092,
  398, 600, 640, 961, 402, 816, 448, 714, 726, 720, 456, 1080, 410, 756, 552, 728, 480, 936,
  504, 882, 560, 720, 420, 1344, 422, 636, 624, 810, 558, 864, 496, 756, 672, 792, 432, 1240,
  434, 768, 720, 770, 480, 888, 440, 1080, 741, 756, 444, 1064, 540, 672, 600, 1016, 450, 1209,
  504, 798, 608, 684, 672, 1200, 458, 690, 720, 1008, 462, 1152, 464, 930, 768, 702, 468, 1274,
  544, 864, 632, 900, 528, 960, 620, 1008, 702, 720, 480, 1512, 532, 726, 768, 931, 588, 1092,
  488, 930, 656, 1026, 492, 1176, 540, 840, 936, 992, 576, 1008, 500, 1092, 672, 756, 504, 1560,
  612, 864, 732, 896, 510, 1296, 592, 1023, 800, 774, 624, 1232, 576, 912, 696, 1260, 522, 1170,
  524, 924, 992, 792, 576, 1488, 553, 972, 780, 1120, 588, 1080, 648, 1020, 720, 810, 684, 1680,
  542, 816, 728, 1134, 660, 1344, 548, 966, 806, 1116, 600, 1440, 640, 834, 912, 980, 558, 1248,
  616, 1488, 864, 846, 564, 1344, 684, 852, 968, 1080, 570, 1440, 572, 1176, 768, 1008, 744, 1651,
  578, 921, 776, 1260, 672, 1176, 648, 1110, 1092, 882, 588, 1596, 640, 1080, 792, 1178, 594, 1440,
  864, 1050, 800, 1008, 600, 1860, 602, 1056, 884, 1064, 798, 1224, 608, 1260, 960, 1116, 672, 1638,
  614, 924, 1008, 1440, 618, 1248, 620, 1344, 960, 936, 720, 1736, 781, 942, 960, 1106, 684, 1872,
  632, 1200, 848, 954, 768, 1512, 798, 1080, 936, 1530, 642, 1296, 644, 1344, 1056, 1080, 648, 1815,
  720, 1302, 1024, 1148, 654, 1320, 792, 1302, 962, 1152, 660, 2016, 662, 996, 1008, 1260, 960, 1482,
  720, 1176, 896, 1224, 744, 2016, 674, 1014, 1240, 1281, 678, 1368, 784, 1620, 912, 1152, 684, 1820,
  828, 1200, 920, 1364, 756, 1728, 692, 1218, 1248, 1044, 840, 1800, 756, 1050, 936, 1736, 702, 1680,
  760, 1524, 1152, 1062, 816, 1680, 710, 1296, 1040, 1350, 768, 1728, 1008, 1260, 960, 1080, 720, 2418,
  832, 1143, 968, 1274, 930, 1596, 728, 1680, 1093, 1332, 792, 1736, 734, 1104, 1368, 1512, 816, 1638,
  740, 1596, 1120, 1296, 744, 1920, 900, 1122, 1092, 1512, 864, 1872, 752, 1488, 1008, 1260, 912, 2240,
  758, 1140, 1152, 1800, 762, 1536, 880, 1344, 1404, 1152, 840, 2044, 770, 1728, 1032, 1358, 774, 1716,
  992, 1470, 1216, 1170, 840, 2352, 864, 1296, 1200, 1767, 948, 1584, 788, 1386, 1056, 1440, 912, 2340,
  868, 1194, 1296, 1400, 798, 1920, 864, 1953, 1170, 1206, 888, 1904, 1152, 1344, 1080, 1530, 810, 2178,
  812, 1680, 1088, 1368, 984, 2232, 880, 1230, 1456, 1764, 822, 1656, 824, 1560, 1488, 1440, 828, 2184,
  830, 1512, 1112, 1778, 1026, 1680, 1008, 1680, 1280, 1260, 840, 2880, 871, 1266, 1128, 1484, 1098, 1872,
  1064, 1674, 1136, 1674, 912, 2016, 854, 1488, 1560, 1620, 858, 2016, 860, 1848, 1344, 1296, 864, 2520,
  1044, 1302, 1228, 1792, 960, 2160, 952, 1650, 1274, 1440, 1248, 2072, 878, 1320, 1176, 2232, 882, 2223,
  884, 1764, 1440, 1332, 888, 2280, 1024, 1620, 1452, 1568, 960, 1800, 1080, 2040, 1344, 1350, 960, 2821,
  972, 1512, 1408, 1710, 1092, 1824, 908, 1596, 1326, 2016, 912, 2480, 1008, 1374, 1488, 1610, 1056, 2160,
  920, 2160, 1232, 1386, 1008, 2688, 1178, 1392, 1352, 1890, 930, 2304, 1140, 1638, 1248, 1404, 1296, 2730,
  938, 1632, 1256, 2016, 942, 1896, 1008, 1860, 1920, 1584, 948, 2240, 1036, 1860, 1272, 2160, 954, 2106,
  1152, 1680, 1440, 1440, 1104, 3048, 993, 1596, 1404, 1694, 1164, 2304, 968, 1995, 1440, 1764, 972, 2548,
  1120, 1464, 1736, 1922, 978, 1968, 1080, 2394, 1430, 1476, 984, 2520, 1188, 1620, 1536, 1960, 1056, 2808,
  992, 2016, 1328, 1728, 1200, 2352, 998, 1500, 1520, 2340, 1344, 2016, 1080, 1764, 1632, 1512, 1080, 3224,
  1010, 1836, 1352, 2016, 1014, 2196, 1440, 1920, 1482, 1530, 1020, 3024, 1022, 1776, 1536]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def sigmaEval (n : ℕ) := ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.primeFactorsList.count p + 1), p^j

private theorem sigmaEval_eq (n : ℕ) (hn : n ≠ 0) : sigmaEval n = sigma 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors hn]
  simp [sigmaEval,Nat.primeFactorsList_count_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem sigmaPrefix_fast : (List.range' 1 1023).map sigmaEval = sigmaPrefix := by
  decide +kernel

private theorem sigmaPrefix_eq : (List.range' 1 1023).map (sigma 1) = sigmaPrefix := by
  rw [← sigmaPrefix_fast]
  exact List.map_congr_left (fun n hn => (sigmaEval_eq n (by
    obtain ⟨i,_,rfl⟩ := List.mem_range'.mp hn
    omega)).symm)


private def positiveSpan := List.range' 1 1023

private theorem inSpan {k : ℕ} : k∈positiveSpan ↔ 1≤k ∧ k≤1023 := by
  simp only [positiveSpan, List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · intro hk
    exact ⟨k-1,by omega,by omega⟩

private theorem entriesOf (n : ℕ) (hn : n≤1023) :
    (countSigmaLe n)=sigmaPrefix.countP (fun y => y≤n) := by
  have s : (Finset.Icc 1 n).filter (fun k => sigma 1 k≤n) =
      positiveSpan.toFinset.filter (fun k => sigma 1 k≤n) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_Icc,List.mem_toFinset,inSpan]
    constructor
    · rintro ⟨hh,hr⟩; exact ⟨⟨hh.1,hh.2.trans hn⟩,hr⟩
    · rintro ⟨hh,hr⟩; exact ⟨⟨hh.1,(self_le_sigma k hh.1).trans hr⟩,hr⟩
  unfold countSigmaLe
  have nodup : positiveSpan.Nodup := List.nodup_range'
  rw [s, nodup.card_eq_countP,
    ← sigmaPrefix_eq,List.countP_map]
  rfl

-- Stable partitions by successive binary digits preserve all multiplicities.
private def rearrange (xs : List ℕ) : ℕ → List ℕ
  | 0 => xs
  | i+1 =>
    let previous := rearrange xs i
    let low := fun v : ℕ => !(v.testBit i)
    previous.filter low ++ previous.filter (fun v => !low v)

private theorem rearrange_perm (xs : List ℕ) (i : ℕ) : (rearrange xs i).Perm xs := by
  induction i with
  | zero => exact List.Perm.refl _
  | succ i ih => exact (List.filter_append_perm _ _).trans ih

private def compress : List ℕ → List ℕ
  | [] => []
  | x::xs => if xs.head?=some x then compress xs else x::compress xs

private theorem mem_compress {v : ℕ} {xs : List ℕ} : v∈compress xs ↔ v∈xs := by
  induction xs with
  | nil => simp [compress]
  | cons x xs ih =>
    rw [compress]
    split
    next h =>
      have mem : x∈xs := by
        obtain ⟨ys,rfl⟩:=List.head?_eq_some_iff.mp h
        simp
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun he => he.elim (fun e => e ▸ mem) id⟩
    next => simp only [List.mem_cons,ih]

private def distinctPrefix : List ℕ := [
  1, 3, 4, 6, 7, 8, 12, 13, 14, 15, 18, 20, 24, 28, 30, 31, 32, 36,
  38, 39, 40, 42, 44, 48, 54, 56, 57, 60, 62, 63, 68, 72, 74, 78, 80, 84,
  90, 91, 93, 96, 98, 102, 104, 108, 110, 112, 114, 120, 121, 124, 126, 127, 128, 132,
  133, 138, 140, 144, 150, 152, 156, 158, 160, 162, 164, 168, 171, 174, 176, 180, 182, 183,
  186, 192, 194, 195, 198, 200, 204, 210, 212, 216, 217, 222, 224, 228, 230, 234, 240, 242,
  248, 252, 255, 256, 258, 260, 264, 266, 270, 272, 278, 280, 282, 284, 288, 294, 296, 300,
  304, 306, 307, 308, 312, 314, 318, 320, 324, 330, 332, 336, 338, 342, 348, 350, 352, 354,
  360, 363, 364, 368, 372, 374, 378, 380, 381, 384, 390, 392, 396, 398, 399, 400, 402, 403,
  408, 410, 414, 416, 420, 422, 432, 434, 440, 444, 448, 450, 456, 458, 462, 464, 465, 468,
  474, 476, 480, 488, 492, 494, 496, 500, 504, 508, 510, 511, 512, 518, 522, 524, 528, 532,
  540, 542, 544, 546, 548, 549, 552, 553, 558, 560, 564, 570, 572, 576, 578, 582, 588, 592,
  594, 600, 602, 608, 612, 614, 616, 618, 620, 624, 630, 632, 636, 640, 642, 644, 648, 654,
  656, 660, 662, 672, 674, 678, 684, 686, 690, 692, 696, 702, 710, 714, 720, 726, 728, 732,
  734, 740, 741, 744, 752, 756, 758, 760, 762, 768, 770, 774, 776, 780, 781, 784, 788, 792,
  798, 800, 806, 810, 812, 816, 819, 822, 824, 828, 830, 832, 834, 840, 846, 847, 848, 852,
  854, 855, 858, 860, 864, 868, 871, 878, 880, 882, 884, 888, 896, 900, 908, 912, 920, 921,
  924, 930, 931, 936, 938, 942, 948, 952, 954, 960, 961, 962, 966, 968, 972, 978, 980, 984,
  992, 993, 996, 998, 1008, 1010, 1014, 1016, 1020, 1022, 1023, 1024, 1026, 1032, 1036, 1040, 1044, 1050,
  1056, 1062, 1064, 1080, 1088, 1092, 1093, 1098, 1104, 1106, 1110, 1112, 1116, 1120, 1122, 1128, 1134, 1136,
  1140, 1143, 1148, 1152, 1164, 1170, 1176, 1178, 1188, 1194, 1200, 1206, 1209, 1216, 1218, 1224, 1228, 1230,
  1232, 1240, 1248, 1256, 1260, 1266, 1272, 1274, 1280, 1281, 1296, 1302, 1320, 1326, 1328, 1332, 1344, 1350,
  1352, 1358, 1364, 1368, 1374, 1386, 1392, 1400, 1404, 1408, 1430, 1440, 1452, 1456, 1464, 1470, 1476, 1482,
  1484, 1488, 1500, 1512, 1520, 1524, 1530, 1536, 1560, 1568, 1584, 1596, 1610, 1620, 1632, 1638, 1650, 1651,
  1656, 1674, 1680, 1694, 1710, 1716, 1728, 1736, 1764, 1767, 1776, 1778, 1792, 1800, 1815, 1820, 1824, 1836,
  1848, 1860, 1872, 1890, 1896, 1904, 1920, 1922, 1953, 1960, 1968, 1995, 2016, 2040, 2044, 2072, 2106, 2160,
  2178, 2184, 2196, 2223, 2232, 2240, 2280, 2304, 2340, 2352, 2394, 2418, 2480, 2520, 2548, 2688, 2730, 2808,
  2821, 2880, 3024, 3048, 3224]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem recompressed : compress (rearrange sigmaPrefix 12) = distinctPrefix := by decide +kernel

set_option maxRecDepth 10000 in
private theorem distinct_increasing : distinctPrefix.IsChain (·<·) := by decide +kernel

private theorem mem_distinct {v : ℕ} : v∈distinctPrefix ↔ v∈sigmaPrefix := by
  rw [← recompressed,mem_compress]
  exact (rearrange_perm _ _).mem_iff

private theorem imagesOf (n : ℕ) (hn : n≤1023) :
    (values n).card=distinctPrefix.countP (fun y => y≤n) := by
  have s : values n=distinctPrefix.toFinset.filter (fun y => y≤n) := by
    ext y
    simp only [mem_values,Finset.mem_filter,List.mem_toFinset,mem_distinct,
      ← sigmaPrefix_eq,List.mem_map]
    change (y≤n ∧ ∃ k, 0<k ∧ sigma 1 k=y) ↔ (∃ k ∈ positiveSpan,sigma 1 k=y) ∧ y≤n
    constructor
    · rintro ⟨h,k,hk,rfl⟩
      exact ⟨⟨k,inSpan.mpr ⟨hk,(self_le_sigma k hk).trans (h.trans hn)⟩,rfl⟩,h⟩
    · rintro ⟨⟨k,hk,rfl⟩,h⟩
      exact ⟨h,k,(inSpan.mp hk).1,rfl⟩
  rw [s]
  exact List.Nodup.card_eq_countP (List.isChain_iff_pairwise.mp distinct_increasing).nodup

private def prefixRank (n : ℕ) := sigmaPrefix.countP (fun y => y≤n) +
    distinctPrefix.countP (fun y => y≤n)

private theorem rank_correct (n : ℕ) (hn : n≤1023) : a n=(prefixRank n : ℤ)-n := by
  rw [value_identity,entriesOf n hn,imagesOf n hn]
  simp only [prefixRank,Nat.cast_add]

private theorem rank_monotone : Monotone prefixRank := by
  intro x y h
  apply Nat.add_le_add
  all_goals
    apply List.countP_mono_left
    intro a _ hh
    exact decide_eq_true ((of_decide_eq_true hh).trans h)

private abbrev specIndex (n : ℕ) := n=195 ∨ n=403 ∨ n=434
private def safeBlock (l h r : ℕ) : Bool := decide (
    (l=h ∧ specIndex h ∧ r=h+15 ∧ h<687) ∨
    ((h<195 ∨ 195<l) ∧ (h<403 ∨ 403<l) ∧ (h<434 ∨ 434<l) ∧
      r<l+15 ∧ (h<687 ∨ r<l)))

private def rankGoal (n r : ℕ) := r ≤ n+15 ∧ (r=n+15 ↔ specIndex n) ∧ (687≤n → r<n)

-- Each bucket must contain only values in its claimed interval. After the
-- final interval, all unconsumed values must exceed the verified prefix.
private def checkBuckets (l before : ℕ) (data : List ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (1023<l) && data.all (fun y => l≤y)
  | (h,count)::rest =>
    let front := data.take count
    decide (l≤h) && front.all (fun y => l≤y && y≤h) &&
      safeBlock l h (before+front.length) &&
      checkBuckets (h+1) (before+front.length) (data.drop count) rest

private theorem buckets_sound (bs : List (ℕ × ℕ)) (l before : ℕ) (data : List ℕ)
    (good : checkBuckets l before data bs=true) :
    (∀ y∈data, l≤y) ∧
    ∀ n, l≤n → n≤1023 → rankGoal n (before+data.countP (fun y => y≤n)) := by
  induction bs generalizing l before data with
  | nil =>
    simp only [checkBuckets,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at good
    exact ⟨fun y hy => good.2 y hy,fun n hn hz => by omega⟩
  | cons b rest ih =>
    obtain ⟨h,k⟩:=b
    simp only [checkBuckets,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at good
    obtain ⟨⟨⟨lh,front⟩,safe⟩,tail⟩:=good
    obtain ⟨floor,step⟩:=ih (h+1) (before+(data.take k).length) (data.drop k) tail
    have split : data.take k ++ data.drop k = data := List.take_append_drop ..
    constructor
    · intro y hy
      rw [←split,List.mem_append] at hy
      rcases hy with hy|hy
      · exact (front y hy).1
      · have := floor y hy
        omega
    · intro n hn hz
      have cnt : data.countP (fun y => y≤n) =
          (data.take k).countP (fun y => y≤n) + (data.drop k).countP (fun y => y≤n) := by
        conv_lhs => rw [←split,List.countP_append]
      by_cases nh : n≤h
      · have none : (data.drop k).countP (fun y => y≤n) = 0 := by
          apply List.countP_eq_zero.mpr
          intro y hy
          simp only [decide_eq_true_eq]
          have := floor y hy
          omega
        rw [cnt,none,Nat.add_zero]
        have limit := List.countP_le_length (p:=(fun y : ℕ => decide (y≤n))) (l:=data.take k)
        simp only [safeBlock,decide_eq_true_eq,specIndex] at safe
        dsimp only [rankGoal,specIndex]
        rcases safe with ⟨eq,special,cap,small⟩|safe
        · have en : n=h := by omega
          subst n
          have exact_count : (data.take k).countP (fun y => y≤h)=(data.take k).length :=
            List.countP_eq_length.mpr (fun y hy => decide_eq_true (front y hy).2)
          omega
        · omega
      · have full : (data.take k).countP (fun y => y≤n)=(data.take k).length :=
          List.countP_eq_length.mpr (fun y hy => decide_eq_true (le_trans (front y hy).2 (by omega)))
        rw [cnt,full,← Nat.add_assoc]
        exact step n (by omega) hz

-- Its prefix count counts every preimage once and every distinct image once.
private def combined := rearrange (sigmaPrefix ++ distinctPrefix) 12

private theorem combined_rank (n : ℕ) : combined.countP (fun y => y≤n) = prefixRank n := by
  have per := rearrange_perm (sigmaPrefix++distinctPrefix) 12
  unfold combined
  rw [per.countP_eq _,List.countP_append]
  rfl

private def bins : List (ℕ × ℕ) := [
  (12, 15), (23, 11), (31, 11), (39, 9), (47, 8), (55, 7), (61, 9), (71, 6),
  (79, 10), (89, 7), (95, 8), (101, 8), (107, 5), (113, 7), (119, 3), (125, 10),
  (127, 5), (131, 3), (132, 3), (137, 2), (143, 5), (149, 6), (155, 5), (161, 7),
  (167, 4), (170, 7), (175, 4), (179, 2), (181, 5), (182, 3), (185, 2), (191, 3),
  (193, 6), (194, 2), (195, 2), (197, 0), (199, 2), (203, 2), (209, 2), (215, 5),
  (221, 8), (227, 6), (233, 6), (239, 4), (241, 8), (247, 2), (251, 4), (254, 7),
  (255, 2), (257, 2), (259, 2), (263, 2), (265, 3), (269, 2), (271, 4), (277, 3),
  (281, 5), (287, 4), (293, 7), (299, 6), (306, 6), (311, 5), (317, 7), (323, 5),
  (331, 6), (335, 2), (341, 11), (349, 5), (359, 6), (363, 12), (371, 4), (377, 7),
  (383, 7), (389, 7), (395, 6), (398, 4), (401, 5), (402, 2), (403, 3), (407, 0),
  (409, 3), (413, 2), (419, 5), (421, 5), (431, 2), (433, 9), (434, 5), (439, 0),
  (443, 3), (449, 6), (455, 4), (461, 7), (467, 6), (475, 6), (479, 2), (487, 10),
  (499, 9), (503, 2), (509, 13), (517, 6), (527, 7), (541, 12), (551, 13), (559, 8),
  (571, 10), (575, 3), (581, 14), (587, 2), (593, 8), (599, 3), (611, 11), (623, 12),
  (635, 11), (647, 10), (661, 14), (683, 15), (686, 10), (689, 0), (691, 2), (695, 2),
  (701, 2), (719, 9), (725, 16), (731, 8), (740, 6), (743, 2), (755, 10), (759, 11),
  (767, 5), (769, 7), (773, 3), (775, 3), (779, 2), (783, 5), (787, 3), (791, 2),
  (797, 6), (799, 5), (805, 3), (811, 6), (818, 7), (827, 6), (839, 9), (847, 13),
  (857, 8), (863, 4), (867, 11), (877, 5), (883, 9), (895, 7), (911, 9), (929, 16),
  (951, 21), (967, 22), (991, 15), (1007, 12), (1022, 28), (1023, 2)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checkedBins : checkBuckets 1 0 combined bins=true := by decide +kernel

theorem checked_prefix {n : ℕ} (h₁ : 1 ≤ n) (h₂ : n ≤ 1023) :
    a n ≤ 15 ∧ (a n = 15 ↔ n = 195 ∨ n = 403 ∨ n = 434) ∧ (687 ≤ n → a n < 0) := by
  have g := (buckets_sound bins 1 0 combined checkedBins).2 n h₁ h₂
  simp only [Nat.zero_add,combined_rank,rankGoal,specIndex] at g
  rw [rank_correct n h₂]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exact_transition : a 686=0 ∧ a 687=(-1) := by
  rw [rank_correct 686 (by decide),rank_correct 687 (by decide)]
  decide +kernel

end Krizek

namespace OMA.R_oeis_a202275_R1
open OMA.S_oeis_a202275 ArithmeticFunction Krizek

/-- The 1,160 upper-endpoint counts between 1,024 and 299,999,999. -/
def H1 : Prop := ∀ k b : ℕ, 4≤k → k≤22 → 64≤b → b<128 → b*2^k<300000000 →
  let u := min 299999999 ((b+1)*2^k-1)
  let inputs := (Finset.Icc 1 u).filter fun j => sigma 1 j ≤ u
  inputs.card + (inputs.image (sigma 1)).card < b*2^k

/-- The q=4, a=1 specialization of Bennett–Martin–O’Bryant–Rechnitzer,
Corollary 1.6, restricted to integer arguments. -/
def H2 : Prop := ∀ z : ℕ, 800 ≤ z →
  ((((Finset.Icc 1 z).filter (fun p => Nat.Prime p ∧ p % 4 = 1)).card : ℝ))
    ≤ z/(2*Real.log z)*(1+5/(2*Real.log z))

theorem combine
    (smallPrefix : ∀ {n : ℕ}, 1≤n → n≤1023 →
      a n≤15 ∧ (a n=15 ↔ n=195 ∨ n=403 ∨ n=434) ∧ (687≤n → a n<0))
    (h1 : H1) (h2 : H2) : type_of% @OMA.S_oeis_a202275.main := by
  have neg {n : ℕ} (big : 1024≤n) : a n<0 := by
    by_cases hi : n<300000000
    · exact grid_negative h1 big hi
    have bn : 300000000≤n := by omega
    have step := Nat.mul_le_mul_left 10000 (candidates_le_pairs n)
    exact large_negative bn (input_tail bn) (step.trans (Weight.weighted_bound h2 n bn))
  refine ⟨?_,?_,?_⟩
  · intro n hn
    by_cases h : n≤1023
    · exact (smallPrefix hn h).1
    · have := neg (n:=n) (by omega)
      omega
  · ext n
    simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
    by_cases hn : n=0
    · subst n; omega
    by_cases h : n≤1023
    · have E := (smallPrefix (n:=n) (by omega) h).2.1
      omega
    · have := neg (n:=n) (by omega)
      omega
  · intro n hn
    by_cases h : n≤1023
    · exact (smallPrefix (n:=n) (by omega) h).2.2 hn
    · exact neg (by omega)
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a202275.main :=
  combine (fun hl hu => checked_prefix hl hu)
end OMA.R_oeis_a202275_R1
