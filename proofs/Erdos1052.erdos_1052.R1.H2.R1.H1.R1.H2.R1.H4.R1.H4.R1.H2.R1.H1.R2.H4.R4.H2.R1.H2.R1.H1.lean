import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R4_H2_R1_H2_R1
import Mathlib

/-! The sole repeated odd prime is 17. Certify the required
simple support by comparing exact rational abundancy bounds along prime-shift paths. -/

namespace HarvestPrefix
open Finset

/-- The reciprocal mass of a finite set of smooth integers. -/
theorem smooth_mass (S T : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    (smooth : ∀ m ∈ T, m ∈ Nat.factoredNumbers S) :
    (∑ m ∈ T, 1/(m:ℚ)) ≤ ∏ p ∈ S, (p:ℚ)/(p-1) := by
  let f (n : ℕ) : ℝ := (n:ℝ)⁻¹
  have one : f 1=1 := by simp [f]
  have mult {m n : ℕ} (_ : m.Coprime n) : f (m*n)=f m*f n := by simp [f,mul_comm]
  have geo {p : ℕ} (hp : p.Prime) : HasSum (fun k : ℕ => f (p^k)) ((p:ℝ)/(p-1)) := by
    have ph : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have ratio : (p:ℝ)⁻¹<1 := (inv_lt_one₀ (by linarith)).mpr ph
    have series := hasSum_geometric_of_lt_one (by positivity : 0≤(p:ℝ)⁻¹) ratio
    convert series using 1
    · ext k; simp [f]
    · field_simp
  have localSum {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖f (p^k)‖) := by
    simpa [f,Real.norm_eq_abs] using (geo hp).summable
  have all := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    one (fun h => mult h) (fun hp => localSum hp) S).2
  let emb : T ↪ Nat.factoredNumbers S :=
    ⟨fun x => ⟨x.val,smooth x.val x.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun v : Nat.factoredNumbers S => v.val) h)⟩
  have bound := sum_le_hasSum (T.attach.map emb) (fun i _ => by dsimp [f]; positivity) all
  rw [sum_map] at bound
  change (∑ x ∈ T.attach, f x.val) ≤ _ at bound
  rw [sum_attach,filter_true_of_mem pr] at bound
  have eq : (∏ p ∈ S, ∑' k : ℕ, f (p^k)) = ∏ p ∈ S, (p:ℝ)/(p-1) :=
    prod_congr rfl fun p hp => (geo (pr p hp)).tsum_eq
  rw [eq] at bound
  have lift : ((∑ m ∈ T, 1/(m:ℚ) : ℚ):ℝ) ≤ ((∏ p ∈ S, (p:ℚ)/(p-1) : ℚ):ℝ) := by
    push_cast
    simpa only [f,one_div] using bound
  exact_mod_cast lift

theorem product_deficit {ι : Type*} (F : Finset ι) (v : ι → ℚ)
    (range : ∀ i ∈ F, 0 ≤ v i ∧ v i ≤ 1) :
    1-∑ i ∈ F,v i ≤ ∏ i ∈ F,(1-v i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F hp ih =>
    have own := range p (mem_insert_self ..)
    have rest (x) (hx : x∈F) := range x (mem_insert_of_mem hx)
    have nn := Finset.sum_nonneg (fun x hx => (rest x hx).1)
    have lower := mul_le_mul_of_nonneg_left (ih rest) (sub_nonneg.mpr own.2)
    rw [sum_insert hp,prod_insert hp]
    nlinarith [mul_nonneg own.1 nn]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen facts prime_dvd_prime_pow one_add_le_B)

/-- Strip a finite set of known simple primes from the exact balance.
The remaining paths end at successors smooth over the stripped primes and z. -/
theorem prefix_paths {P X : Finset ℕ} {a e z : ℕ} (prime : z.Prime)
    (pr : ∀ p∈P, p.Prime ∧ p≠2) (sub : X⊆P)
    (bal : (2^a+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(a+1)*z^e*(∏ p∈P,p)) :
    ∃ L⊆P\X, (∀ q∈L, ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈insert z X) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^e)*(∏ p∈X,(1+1/(p:ℚ)))*
        (∏ p∈L,((p:ℚ)+1)/(p-1)) := by
  classical
  let K := z^e*(∏ p∈X,p)
  let K' := (1+z^e)*(∏ p∈X,(p+1))
  have expanded : (2^a+1)*K'*(∏ p∈P\X,(p+1)) = 2^(a+1)*K*(∏ p∈P\X,p) := by
    dsimp [K,K']
    rw [←prod_sdiff (f:=fun p : ℕ => p+1) sub,←prod_sdiff (f:=fun p : ℕ => p) sub] at bal
    simpa only [mul_assoc,mul_comm,mul_left_comm] using bal
  have core (r : ℕ) (rr : r.Prime) (h : r∣K) : r∈insert z X := by
    rcases rr.dvd_mul.mp h with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq rr prime).mp (rr.dvd_of_dvd_pow d)))
    · obtain ⟨p,hp,hp'⟩ := (Prime.dvd_finsetProd_iff rr.prime _).mp d
      exact mem_insert_of_mem (((Nat.prime_dvd_prime_iff_eq rr (pr p (sub hp)).1).mp hp') ▸ hp)
  have kp : 0<K := mul_pos (pow_pos prime.pos _) (prod_pos fun p hp => (pr p (sub hp)).1.pos)
  obtain ⟨L,hL,leaf,est⟩ := master_gen (N:=insert z X) (fun p hp => pr p (mem_sdiff.mp hp).1) core kp expanded
    (fun p => ((p:ℚ)+1)/(p-1)) (fun p hp => ⟨one_add_le_B (pr p (mem_sdiff.mp hp).1).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ h => False.elim (h rfl))
  have ratio : (K':ℚ)/K=(1+1/(z:ℚ)^e)*∏ p∈X,(1+1/(p:ℚ)) := by
    have zz : (z:ℚ)≠0 := by exact_mod_cast prime.ne_zero
    dsimp [K,K']; push_cast
    rw [mul_div_mul_comm,←prod_div_distrib]
    congr 1
    · field_simp; ring
    · apply prod_congr rfl
      intro p hp
      have nn : (p:ℚ)≠0 := by exact_mod_cast (pr p (sub hp)).1.ne_zero
      field_simp
  rw [ratio,←mul_assoc] at est
  exact ⟨L,hL,leaf,est⟩

/-- Check a proposed prefix against a spectrum of impossible smooth halves
and one weight for each small prime still available to be supplied. -/
theorem prefix_contra {P X F H : Finset ℕ} {a e z : ℕ} {w : ℕ → ℚ} {cap : ℚ}
    (prime : z.Prime) (z2 : z≠2) (zOut : z∉P) (pr : ∀ p∈P, p.Prime ∧ p≠2)
    (sub : X⊆P) (Fsub : F⊆X)
    (bal : (2^a+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(a+1)*z^e*(∏ p∈P,p))
    (allowed : ∀ q∈P\X, ∀ r : ℕ, r.Prime → r≠2 → r≠z → r∣q+1 → r∈X → r∈F)
    (sample : ∀ t∈H, t∈Nat.factoredNumbers ({2,z}:Finset ℕ))
    (missing : ∀ q∈P\X, (q+1)/2∉H)
    (fee : ∀ c∈F, 0≤w c)
    (mixed : ∀ q∈P\X, (∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈insert z F) →
      ∀ c∈F, c∣q+1 → 2/((q:ℚ)+1)≤w c)
    (seedCap : (1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^e) ≤ cap)
    (gap : cap*(∏ p∈X,(1+1/(p:ℚ))) <
      2*(1-(2*(z:ℚ)/(z-1)-(∑ t∈H,1/(t:ℚ)) + (∑ c∈F,w c)))) : False := by
  classical
  obtain ⟨L,subL,endL,pressure⟩ := prefix_paths prime pr sub bal
  obtain ⟨_,_,uniq,_⟩ := facts pr (prime_dvd_prime_pow prime) bal
  let M := L.filter (fun q => ∃ c∈F, c∣q+1)
  let D := L\M
  have ms : M⊆L := filter_subset _ _
  have ds : D⊆L := sdiff_subset
  have pure (q) (hq : q∈D) (r : ℕ) (rp : r.Prime) (r2 : r≠2) (dv : r∣q+1) : r=z := by
    by_contra ne
    have rx := (mem_insert.mp (endL q (ds hq) r rp r2 dv)).resolve_left ne
    have rf := allowed q (subL (ds hq)) r rp r2 ne dv rx
    exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨ds hq,r,rf,dv⟩)
  let half (q : ℕ) := (q+1)/2
  let I := D.image half
  have even (q) (hq : q∈L) : half q*2=q+1 := by
    obtain ⟨pp,p2⟩ := pr q (mem_sdiff.mp (subL hq)).1
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
    dsimp [half]; omega
  have sm (q) (hq : q∈D) : half q∈Nat.factoredNumbers ({2,z}:Finset ℕ) := by
    have s : q+1∈Nat.factoredNumbers ({2,z}:Finset ℕ) := by
      apply Nat.mem_factoredNumbers'.mpr
      intro r rp dv
      by_cases h : r=2
      · exact mem_insert.mpr (Or.inl h)
      · simp [pure q hq r rp h dv]
    exact Nat.mem_factoredNumbers_of_dvd s ⟨2,(even q (ds hq)).symm⟩
  have dis : Disjoint H I := disjoint_left.mpr (by
    intro t ht hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact missing q (subL (ds hq)) ht)
  have mass := smooth_mass ({2,z}:Finset ℕ) (H∪I) (by
    intro p hp; rcases mem_insert.mp hp with rfl|h
    · exact Nat.prime_two
    · exact mem_singleton.mp h ▸ prime) (by
    intro t ht; rcases mem_union.mp ht with ht|ht
    · exact sample t ht
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp ht; exact sm q hq)
  have dweight : (∑ t∈I,1/(t:ℚ))=∑ q∈D,2/((q:ℚ)+1) := by
    rw [show I=D.image half from rfl,sum_image (by
      intro q hq p hp eq; have := even q (ds hq); have := even p (ds hp); omega)]
    apply sum_congr rfl
    intro q hq
    have eq : (half q:ℚ)*2=(q:ℚ)+1 := by exact_mod_cast even q (ds hq)
    have pos : (0:ℚ)<half q := by
      have : (0:ℚ)<(q:ℚ)+1 := by positivity
      linarith
    field_simp; linarith
  rw [sum_union dis,dweight,prod_insert (by simp [Ne.symm z2]),prod_singleton] at mass
  norm_num only [Nat.cast_ofNat,show (2:ℚ)/(2-1)=2 by norm_num] at mass
  let pick (q : ℕ) (h : q∈M) := Classical.choose (mem_filter.mp h).2
  have picked (q : ℕ) (h : q∈M) : pick q h∈F ∧ pick q h∣q+1 := Classical.choose_spec (mem_filter.mp h).2
  let g (q : ℕ) := if h : q∈M then pick q h else 0
  have gf (q) (hq : q∈M) : g q∈F ∧ g q∣q+1 := by simpa only [g,dif_pos hq] using picked q hq
  have gprime (q) (hq : q∈M) := pr (g q) (sub (Fsub (gf q hq).1))
  have inj : Set.InjOn g M := by
    intro q hq p hp eq
    have nZ : g q ∉ ({z}:Finset ℕ) := by
      intro h; exact zOut ((mem_singleton.mp h) ▸ sub (Fsub (gf q hq).1))
    exact uniq (g q) (gprime q hq).1 (gprime q hq).2 nZ q (mem_sdiff.mp (subL (ms hq))).1
      p (mem_sdiff.mp (subL (ms hp))).1 (gf q hq).2 (eq ▸ (gf p hp).2)
  have ims : M.image g⊆F := by intro c hc; obtain ⟨q,hq,rfl⟩ := mem_image.mp hc; exact (gf q hq).1
  have mw : (∑ q∈M,2/((q:ℚ)+1))≤∑ c∈F,w c := by
    calc _ ≤ ∑ q∈M,w (g q) := sum_le_sum (by
           intro q hq
           apply mixed q (subL (ms hq)) _ (g q) (gf q hq).1 (gf q hq).2
           intro r rp r2 dr
           rcases mem_insert.mp (endL q (ms hq) r rp r2 dr) with rz|rx
           · exact mem_insert.mpr (Or.inl rz)
           · by_cases rz : r=z
             · exact mem_insert.mpr (Or.inl rz)
             · exact mem_insert_of_mem (allowed q (subL (ms hq)) r rp r2 rz dr rx))
         _ = ∑ c∈M.image g,w c := (sum_image inj).symm
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg ims (fun c hc _ => fee c hc)
  let v (q : ℕ) := 2/((q:ℚ)+1)
  have pp (q) (hq : q∈L) : (1:ℚ)<q := by exact_mod_cast (pr q (mem_sdiff.mp (subL hq)).1).1.one_lt
  have range (q) (hq : q∈L) : 0≤v q ∧ v q≤1 := by
    dsimp [v]; exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith [pp q hq])⟩
  have loss := product_deficit L v range
  rw [←sum_sdiff ms] at loss
  change 1-((∑ q∈D,2/((q:ℚ)+1))+(∑ q∈M,2/((q:ℚ)+1))) ≤ _ at loss
  have positive : 0≤∏ q∈L,(1-v q) := prod_nonneg (fun q hq => by linarith [(range q hq).2])
  have scale := mul_le_mul_of_nonneg_right pressure positive
  have inv : (∏ q∈L,((q:ℚ)+1)/(q-1))*(∏ q∈L,(1-v q))=1 := by
    rw [←prod_mul_distrib]; apply prod_eq_one
    intro q hq
    dsimp [v]; have hi := pp q hq
    field_simp [show (q:ℚ)-1≠0 by linarith,show (q:ℚ)+1≠0 by linarith]; ring
  rw [mul_assoc _ (∏ q∈L,((q:ℚ)+1)/(q-1)),inv,mul_one] at scale
  have cap' := mul_le_mul_of_nonneg_right seedCap
    (show 0≤∏ p∈X,(1+1/(p:ℚ)) from prod_nonneg (fun _ _ => by positivity))
  linarith only [gap,scale,cap',mass,mw,loss,show 2*((z:ℚ)/(z-1))=2*(z:ℚ)/(z-1) by ring]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow two_pow_mul_pow_of_odd_primes_eq)

theorem initial_below {a e z : ℕ} {P X : Finset ℕ} (zp : z.Prime) (sub : X⊆P)
    (pr : ∀ p∈P, p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(a+1)*z^e*(∏ p∈P,p)) :
    (∏ p∈X,(1+1/(p:ℚ))) < 2 := by
  have prod_p : (∏ p∈P,(p:ℚ))≠0 := (prod_pos (fun p hp => by exact_mod_cast (pr p hp).1.pos : ∀ p∈P,(0:ℚ)<p)).ne'
  have ratio : (∏ p∈P,((p:ℚ)+1))/(∏ p∈P,(p:ℚ))=∏ p∈P,(1+1/(p:ℚ)) := by
    rw [←prod_div_distrib]; apply prod_congr rfl
    intro p hp
    have pos : (p:ℚ)≠0 := by exact_mod_cast (pr p hp).1.ne_zero
    field_simp
  have zpos : (0:ℚ)<z := by exact_mod_cast zp.pos
  have eq : ((2:ℚ)^a+1)*(1+(z:ℚ)^e)*(∏ p∈P,((p:ℚ)+1)) =
      (2:ℚ)^(a+1)*(z:ℚ)^e*(∏ p∈P,(p:ℚ)) := by
    simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
      congrArg (fun v : ℕ => (v:ℚ)) bal
  have lower : (1:ℚ)<(1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^e) :=
    one_lt_mul_of_lt_of_le (lt_add_of_pos_right _ (by positivity))
      (le_add_of_nonneg_right (by positivity))
  have posP : (0:ℚ)<∏ p∈P,(1+1/(p:ℚ)) := prod_pos (fun _ _ => by positivity)
  have eq2 : (1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^e)*(∏ p∈P,(1+1/(p:ℚ)))=2 := by
    rw [←ratio]
    field_simp
    rw [pow_succ] at eq
    linarith only [eq]
  have mono := prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) sub
    (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  exact mono.trans_lt ((lt_mul_of_one_lt_left posP lower).trans_eq eq2)

/-- Put the unrestricted powers of 2 and z aside. Each of the remaining
small prime factors occurs at most once, hence their product divides the
product of the available primes. -/
theorem split_cofactor (w z : ℕ) (F : Finset ℕ) (wn : 0<w)
    (all : ∀ p : ℕ, p.Prime → p≠2 → p∣w → p∈insert z F)
    (sq : ∀ p∈F, ¬p^2∣w) :
    ∃ i j : ℕ, ∃ V ∈ F.powerset, w=2^i*z^j*(∏ p∈V,p) := by
  classical
  let V := w.primeFactors.filter (fun p => p≠2 ∧ p≠z)
  have incl : V⊆F := by
    intro p hp
    obtain ⟨pw,p2,pz⟩ := mem_filter.mp hp
    exact (mem_insert.mp (all p (Nat.prime_of_mem_primeFactors pw) p2 (Nat.dvd_of_mem_primeFactors pw))).resolve_left pz
  let d := ∏ p∈V,p
  have dw : d∣w := (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd w)
  obtain ⟨K,hK⟩ := dw
  have kn : K≠0 := by rintro rfl; simp_all
  obtain ⟨i,j,ij⟩ := two_pow_mul_pow_of_odd_primes_eq (z:=z) kn (by
    intro p prime p2 pk
    by_contra pz
    have pw := pk.trans ((show K∣w by rw [hK]; exact dvd_mul_left ..))
    have pm : p∈V := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,pw,wn.ne'⟩,p2,pz⟩
    have pd : p∣d := dvd_prod_of_mem (fun x => x) pm
    apply sq p (incl pm)
    rw [hK,pow_two]
    exact mul_dvd_mul pd pk)
  exact ⟨i,j,V,mem_powerset.mpr incl,by rw [hK,ij,mul_comm d]⟩

/-- A state is specified by known members X, missing members Y, and
individual lower bounds k(c) on the cofactors (q+1)/c. A finite grid of
power and divisor tests certifies all individual bounds. -/
theorem check_prefix {a e z : ℕ} {P : Finset ℕ} {cap : ℚ}
    (zp : z.Prime) (z2 : z≠2) (zOut : z∉P) (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(a+1)*z^e*(∏ p∈P,p))
    (seed : (1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^e) ≤ cap)
    (trial : List ℕ) (X Y : Finset ℕ) (T I J : ℕ) (k : ℕ → ℕ)
    (sub : X⊆P) (out : Disjoint Y P) (p3 : ∀ q∈P \ X, q%3=1)
    (numeric :
      let F := X.filter (fun p => ∀ u∈X, ¬p∣u+1)
      let abundance := ∏ p∈X,(1+1/(p:ℚ))
      let refused (v : ℕ) := v%3≠1 ∨ v∈X ∨ v∈Y ∨
        (∃ d∈trial, 1<d ∧ d<v ∧ d∣v) ∨ 2 ≤ abundance*(1+1/(v:ℚ))
      let G := (range (T.log2+1)) ×ˢ (range (Nat.log z T+1))
      let H := (G.image (fun u => 2^u.1*z^u.2)).filter (fun t => t≤T ∧ refused (2*t-1))
      (∀ c∈F, 0<k c ∧ k c≤2^I ∧ k c≤z^J ∧ ∀ i∈Finset.range I, ∀ j∈Finset.range J,
        ∀ V∈(F.erase c).powerset,
          let v := 2^i*z^j*(∏ p∈V,p)
          v<k c → refused (c*v-1)) ∧
      cap*abundance < 2*(1-(2*(z:ℚ)/(z-1)-(∑ t∈H,1/(t:ℚ))+
        ∑ c∈F,2/((c:ℚ)*(k c:ℚ))))) : False := by
  classical
  let F := X.filter (fun p => ∀ u∈X, ¬p∣u+1)
  let A := ∏ p∈X,(1+1/(p:ℚ))
  let refused (v : ℕ) := v%3≠1 ∨ v∈X ∨ v∈Y ∨
    (∃ d∈trial, 1<d ∧ d<v ∧ d∣v) ∨ 2≤A*(1+1/(v:ℚ))
  let G := (range (T.log2+1)) ×ˢ (range (Nat.log z T+1))
  let H := (G.image (fun u => 2^u.1*z^u.2)).filter (fun t => t≤T ∧ refused (2*t-1))
  obtain ⟨cal,gap⟩ := numeric
  have fs : F⊆X := filter_subset _ _
  have possible {q} (hq : q∈P\X) : ¬refused q := by
    obtain ⟨pm,px⟩ := mem_sdiff.mp hq
    have h := initial_below zp (insert_subset pm sub) pr bal
    rw [prod_insert px,mul_comm] at h
    have qr := p3 q hq
    rintro (bad|bad|bad|⟨d,_,d1,dq,dv⟩|bad)
    · exact bad qr
    · exact px bad
    · exact disjoint_left.mp out bad pm
    · exact ((Nat.dvd_prime (pr q pm).1).mp dv).elim d1.ne' dq.ne
    · exact h.not_ge bad
  obtain ⟨_,_,uniq,_,_,nosq,_⟩ := facts pr (prime_dvd_prime_pow zp) bal
  have noZ (p) (hp : p∈F) : p∉({z}:Finset ℕ) := by
    rintro h; exact zOut ((mem_singleton.mp h) ▸ sub (fs hp))
  apply prefix_contra (X:=X) (F:=F) (H:=H) (w:=fun c => 2/((c:ℚ)*(k c:ℚ))) zp z2 zOut pr sub fs bal
  · intro q hq r rp r2 ne dr rx
    apply mem_filter.mpr; refine ⟨rx,?_⟩
    intro u hu du
    have eq := uniq r rp r2 (by simpa using ne) q (mem_sdiff.mp hq).1 u (sub hu) dr du
    exact (mem_sdiff.mp hq).2 (eq ▸ hu)
  · intro t ht
    obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    apply Nat.mem_factoredNumbers'.mpr
    intro p pp dv
    rcases pp.dvd_mul.mp dv with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow d)))
    · exact mem_insert_of_mem (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp zp).mp (pp.dvd_of_dvd_pow d)))
  · intro q hq hh
    obtain ⟨pm,_⟩ := mem_sdiff.mp hq
    have odd := Nat.odd_iff.mp ((pr q pm).1.odd_of_ne_two (pr q pm).2)
    have blocked : refused (2*((q+1)/2)-1) := (mem_filter.mp hh).2.2
    rw [show 2*((q+1)/2)-1=q by omega] at blocked
    exact possible hq blocked
  · intro c hc; positivity
  · intro q hq all c cf cq
    have cp := pr c (sub (fs cf))
    obtain ⟨t,ct⟩ := cq
    have tp : 0<t := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      simp at ct
    have dqt : t∣q+1 := ct ▸ dvd_mul_left _ _
    have ns (b) (bf : b∈F) : ¬b^2∣q+1 := by
      obtain ⟨bp,b2⟩ := pr b (sub (fs bf))
      simpa only [pow_two] using nosq b bp b2 (noZ b bf) q (mem_sdiff.mp hq).1
    have notct : ¬c∣t := fun d => ns c cf (by rw [ct,pow_two]; exact Nat.mul_dvd_mul_left c d)
    obtain ⟨i,j,V,Vmem,eq⟩ := split_cofactor t z (F.erase c) tp (by
      intro p pp p2 dp
      rcases mem_insert.mp (all p pp p2 (dp.trans dqt)) with rz|rf
      · exact mem_insert.mpr (Or.inl rz)
      · have ne : p≠c := fun eq => notct (eq ▸ dp)
        exact mem_insert_of_mem (mem_erase.mpr ⟨ne,rf⟩))
      (fun b hb ds => ns b (mem_of_mem_erase hb) (ds.trans dqt))
    have lower : k c ≤ t := by
      by_contra! small
      obtain ⟨_,ki,kj,grid⟩ := cal c cf
      let d := ∏ b∈V,b
      have dp : 0<d := prod_pos (fun b hb =>
        (pr b (sub (fs (mem_of_mem_erase (mem_powerset.mp Vmem hb))))).1.pos)
      change t=2^i*z^j*d at eq
      have zpow : 0<z^j := pow_pos zp.pos _
      have two : 0<2^i := by positivity
      have vi : 2^i≤t := by rw [eq]; nlinarith [Nat.le_mul_of_pos_right (2^i) zpow,Nat.le_mul_of_pos_right (2^i*z^j) dp]
      have vj : z^j≤t := by rw [eq]; nlinarith [Nat.le_mul_of_pos_left (z^j) two,Nat.le_mul_of_pos_right (2^i*z^j) dp]
      have il : i<I := by
        by_contra! le; have rev := Nat.pow_le_pow_right (by decide : 0<2) le; omega
      have jl : j<J := by
        by_contra! le; have rev := Nat.pow_le_pow_right zp.pos le; omega
      have bad := grid i (mem_range.mpr il) j (mem_range.mpr jl) V Vmem (eq ▸ small)
      change refused (c*(2^i*z^j*d)-1) at bad
      rw [←eq,←ct,Nat.add_sub_cancel] at bad
      exact possible hq bad
    have cqpos : (0:ℚ)<c := by exact_mod_cast cp.1.pos
    have kpos : (0:ℚ)<k c := by exact_mod_cast (cal c cf).1
    have bound : (c:ℚ)*(k c:ℚ)≤(q:ℚ)+1 := by exact_mod_cast (show c*k c≤q+1 from ct ▸ Nat.mul_le_mul_left c lower)
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos cqpos kpos) bound
  · exact seed
  · exact gap


end HarvestPrefix

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem reciprocal_pow_mono {x : ℚ} (hx : 1 ≤ x) {m n : ℕ} (hmn : m ≤ n) :
    1 + 1 / x ^ n ≤ 1 + 1 / x ^ m := by
  have hpos : 0 < x := by linarith
  have hpow : x ^ m ≤ x ^ n := pow_le_pow_right₀ hx hmn
  linarith only [one_div_le_one_div_of_le (pow_pos hpos m) hpow]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R4_H2_R1_H2_R1.H1 := by
  rintro n ⟨hn,spec,ephase,_,h11,h7,h13,h31,h43⟩ ha0
  classical
  let a := n.factorization 2
  let e := n.factorization 17
  let d : ℕ := 11
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  have ha : 64 ≤ a := by
    dsimp [a]
    rw [Nat.factorization_def _ Nat.prime_two]
    omega
  have p17 : Nat.Prime 17 := by decide
  have h17sq := ((spec 17).mpr rfl).2.2
  have h17n := (dvd_pow_self 17 (by decide : 2 ≠ 0)).trans h17sq
  have h17 : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨p17,h17n,hn.2.ne'⟩
  have he2 : 2 ≤ e := (p17.pow_dvd_iff_le_factorization hn.2.ne').mp h17sq
  have he : 32 ≤ e := by
    change e % 32 = 0 at ephase
    omega
  have fromN (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp17 : p ≠ 17) (pd : p ∣ n) :
      p ∈ P := by
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp,pd,hn.2.ne'⟩⟩, ?_⟩
    simpa using hp17
  have fromP (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_filter.mp hp).1).2
  obtain ⟨pr, balance⟩ := kernel_balance_one hn h17 (by decide)
    (simple_of_unique_repeated hn.2.ne' spec).2
  have bal : (2^a+1)*(1+17^e)*(∏ p∈P,(p+1)) = 2^(a+1)*17^e*(∏p∈P,p) := by
    exact balance
  obtain ⟨supply, _, unique, _, _, _, _, _⟩ := facts pr (prime_dvd_prime_pow p17) bal
  have donor : d ∈ P := fromN d (by decide) (by decide) (by decide) h11
  have hP3 : 3 ∈ P := supply 3 (by decide) (by decide) (by decide) d donor (by decide)
  have no3 (q : ℕ) (hq : q ∈ P) (hqd : q ≠ d) : q % 3 ≠ 2 := by
    intro hit
    have hd : 3 ∣ q + 1 := by omega
    apply hqd
    exact unique 3 (by decide) (by decide) (by decide) q hq d donor hd (by decide)
  have residue (q : ℕ) (hq : q∈P) (hq3 : q ≠ 3) (hqd : q ≠ d) : q % 3 = 1 := by
    have h0 : q % 3 ≠ 0 := by
      intro hz
      exact hq3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (pr q hq).1).mp
        (Nat.dvd_of_mod_eq_zero hz)).symm
    have h2 := no3 q hq hqd
    omega
  have zOut : 17 ∉ P := by simp [P]
  let cap := (1+1/(2:ℚ)^64)*(1+1/(17:ℚ)^32)
  have seed : (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e) ≤ cap := by
    exact mul_le_mul (reciprocal_pow_mono (by norm_num) ha)
      (reciprocal_pow_mono (by norm_num) he) (by positivity) (by positivity)
  have reject := HarvestPrefix.check_prefix p17 (by decide) zOut pr bal seed
  have hP11 : 11 ∈ P := donor
  have hP7 : 7 ∈ P := fromN 7 (by decide) (by decide) (by decide) h7
  have hP13 : 13 ∈ P := fromN 13 (by decide) (by decide) (by decide) h13
  have hP31 : 31 ∈ P := fromN 31 (by decide) (by decide) (by decide) h31
  have hP43 : 43 ∈ P := fromN 43 (by decide) (by decide) (by decide) h43
  have hP5 : 5 ∉ P := fun hit => no3 5 hit (by decide) (by decide)
  have hP47 : 47 ∉ P := fun hit => no3 47 hit (by decide) (by decide)
  have forced : ({61, 67} : Finset ℕ) ⊆ P := by
    by_cases hP61 : 61 ∈ P
    · by_cases hP67 : 67 ∈ P
      · simp [Finset.insert_subset_iff,hP61,hP67]
      · by_cases hP103 : 103 ∈ P
        · by_cases hP127 : 127 ∈ P
          · exact (reject [2, 5, 7, 11, 17, 19, 23, 37, 67] ({3, 7, 11, 13, 31, 43, 61, 103, 127} : Finset ℕ) ({5, 47, 67} : Finset ℕ) 8192 7 2
              (fun c => if c = 43 then 128 else if c = 61 then 8 else if c = 103 then 8 else if c = 127 then 122 else 1)
              (by simp [Finset.insert_subset_iff,hP3,hP7,hP11,hP13,hP31,hP43,hP61,hP103,hP127])
              (by simp [Finset.disjoint_insert_left,hP5,hP47,hP67])
              (by
                intro q hq
                obtain ⟨hqp,hqx⟩ := Finset.mem_sdiff.mp hq
                exact residue q hqp (fun h => hqx (h ▸ (by decide : 3 ∈ ({3, 7, 11, 13, 31, 43, 61, 103, 127} : Finset ℕ))))
                  (fun h => hqx (h ▸ (by decide : 11 ∈ ({3, 7, 11, 13, 31, 43, 61, 103, 127} : Finset ℕ)))))
              (by decide +kernel)).elim
          · exact (reject [2, 5, 7, 11, 37] ({3, 7, 11, 13, 31, 43, 61, 103} : Finset ℕ) ({5, 47, 67, 127} : Finset ℕ) 512 7 2
              (fun c => if c = 43 then 128 else if c = 61 then 8 else if c = 103 then 8 else 1)
              (by simp [Finset.insert_subset_iff,hP3,hP7,hP11,hP13,hP31,hP43,hP61,hP103])
              (by simp [Finset.disjoint_insert_left,hP5,hP47,hP67,hP127])
              (by
                intro q hq
                obtain ⟨hqp,hqx⟩ := Finset.mem_sdiff.mp hq
                exact residue q hqp (fun h => hqx (h ▸ (by decide : 3 ∈ ({3, 7, 11, 13, 31, 43, 61, 103} : Finset ℕ))))
                  (fun h => hqx (h ▸ (by decide : 11 ∈ ({3, 7, 11, 13, 31, 43, 61, 103} : Finset ℕ)))))
              (by decide +kernel)).elim
        · exact (reject [2, 5, 7, 11, 19, 23] ({3, 7, 11, 13, 31, 43, 61} : Finset ℕ) ({5, 47, 67, 103} : Finset ℕ) 8192 7 2
            (fun c => if c = 13 then 68 else if c = 43 then 26 else if c = 61 then 8 else 1)
            (by simp [Finset.insert_subset_iff,hP3,hP7,hP11,hP13,hP31,hP43,hP61])
            (by simp [Finset.disjoint_insert_left,hP5,hP47,hP67,hP103])
            (by
              intro q hq
              obtain ⟨hqp,hqx⟩ := Finset.mem_sdiff.mp hq
              exact residue q hqp (fun h => hqx (h ▸ (by decide : 3 ∈ ({3, 7, 11, 13, 31, 43, 61} : Finset ℕ))))
                (fun h => hqx (h ▸ (by decide : 11 ∈ ({3, 7, 11, 13, 31, 43, 61} : Finset ℕ)))))
            (by decide +kernel)).elim
    · by_cases hP67 : 67 ∈ P
      · by_cases hP103 : 103 ∈ P
        · by_cases hP127 : 127 ∈ P
          · exact (reject [2, 5, 7, 11, 13, 17, 23, 37] ({3, 7, 11, 13, 31, 43, 67, 103, 127} : Finset ℕ) ({5, 47, 61} : Finset ℕ) 2048 7 2
              (fun c => if c = 31 then 32 else if c = 43 then 128 else if c = 67 then 32 else if c = 103 then 8 else if c = 127 then 62 else 1)
              (by simp [Finset.insert_subset_iff,hP3,hP7,hP11,hP13,hP31,hP43,hP67,hP103,hP127])
              (by simp [Finset.disjoint_insert_left,hP5,hP47,hP61])
              (by
                intro q hq
                obtain ⟨hqp,hqx⟩ := Finset.mem_sdiff.mp hq
                exact residue q hqp (fun h => hqx (h ▸ (by decide : 3 ∈ ({3, 7, 11, 13, 31, 43, 67, 103, 127} : Finset ℕ))))
                  (fun h => hqx (h ▸ (by decide : 11 ∈ ({3, 7, 11, 13, 31, 43, 67, 103, 127} : Finset ℕ)))))
              (by decide +kernel)).elim
          · exact (reject [2, 5, 7, 13, 37] ({3, 7, 11, 13, 31, 43, 67, 103} : Finset ℕ) ({5, 47, 61, 127} : Finset ℕ) 512 7 2
              (fun c => if c = 31 then 32 else if c = 43 then 128 else if c = 67 then 32 else if c = 103 then 8 else 1)
              (by simp [Finset.insert_subset_iff,hP3,hP7,hP11,hP13,hP31,hP43,hP67,hP103])
              (by simp [Finset.disjoint_insert_left,hP5,hP47,hP61,hP127])
              (by
                intro q hq
                obtain ⟨hqp,hqx⟩ := Finset.mem_sdiff.mp hq
                exact residue q hqp (fun h => hqx (h ▸ (by decide : 3 ∈ ({3, 7, 11, 13, 31, 43, 67, 103} : Finset ℕ))))
                  (fun h => hqx (h ▸ (by decide : 11 ∈ ({3, 7, 11, 13, 31, 43, 67, 103} : Finset ℕ)))))
              (by decide +kernel)).elim
        · exact (reject [2, 5, 7, 13, 23] ({3, 7, 11, 13, 31, 43, 67} : Finset ℕ) ({5, 47, 61, 103} : Finset ℕ) 2048 7 2
            (fun c => if c = 13 then 68 else if c = 31 then 32 else if c = 43 then 26 else if c = 67 then 26 else 1)
            (by simp [Finset.insert_subset_iff,hP3,hP7,hP11,hP13,hP31,hP43,hP67])
            (by simp [Finset.disjoint_insert_left,hP5,hP47,hP61,hP103])
            (by
              intro q hq
              obtain ⟨hqp,hqx⟩ := Finset.mem_sdiff.mp hq
              exact residue q hqp (fun h => hqx (h ▸ (by decide : 3 ∈ ({3, 7, 11, 13, 31, 43, 67} : Finset ℕ))))
                (fun h => hqx (h ▸ (by decide : 11 ∈ ({3, 7, 11, 13, 31, 43, 67} : Finset ℕ)))))
            (by decide +kernel)).elim
      · exact (reject [2, 5, 7, 13, 19, 23] ({3, 7, 11, 13, 31, 43} : Finset ℕ) ({5, 47, 61, 67} : Finset ℕ) 4096 5 2
          (fun c => if c = 13 then 8 else if c = 31 then 32 else if c = 43 then 26 else 1)
          (by simp [Finset.insert_subset_iff,hP3,hP7,hP11,hP13,hP31,hP43])
          (by simp [Finset.disjoint_insert_left,hP5,hP47,hP61,hP67])
          (by
            intro q hq
            obtain ⟨hqp,hqx⟩ := Finset.mem_sdiff.mp hq
            exact residue q hqp (fun h => hqx (h ▸ (by decide : 3 ∈ ({3, 7, 11, 13, 31, 43} : Finset ℕ))))
              (fun h => hqx (h ▸ (by decide : 11 ∈ ({3, 7, 11, 13, 31, 43} : Finset ℕ)))))
          (by decide +kernel)).elim
  exact ⟨fromP 61 (forced (by decide)), fromP 67 (forced (by decide))⟩
