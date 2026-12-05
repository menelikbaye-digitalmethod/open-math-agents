import OMAStatements.S_oeis_a123929

namespace OMA.S_oeis_a123929
open Finset
theorem scan_bounds (n : ℕ) :
    (∀q∈(scan n).atoms,2≤q ∧ q<n) ∧ (∀q∈(scan n).skips,2≤q ∧ q<n) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have upa (q : ℕ) (h : q∈(scan n).atoms) : 2 ≤ q ∧ q < n+1 :=
      ⟨(ih.1 q h).1, (ih.1 q h).2.trans (Nat.lt_succ_self n)⟩
    have ups (q : ℕ) (h : q∈(scan n).skips) : 2 ≤ q ∧ q < n+1 :=
      ⟨(ih.2 q h).1, (ih.2 q h).2.trans (Nat.lt_succ_self n)⟩
    rw [scan,advance]
    split_ifs with he hb
    · exact ⟨fun q h => (mem_insert.mp h).elim (fun eq => by subst q;exact ⟨he.1,Nat.lt_succ_self n⟩) (upa q),ups⟩
    · exact ⟨upa,fun q h => (mem_insert.mp h).elim (fun eq => by subst q;exact ⟨he.1,Nat.lt_succ_self n⟩) (ups q)⟩
    · exact ⟨upa,ups⟩

theorem past {m j : ℕ} (hj : j < m) :
    (j∈(scan (m+1)).atoms ↔ j∈(scan m).atoms) ∧
    (j∈(scan (m+1)).skips ↔ j∈(scan m).skips) := by
  rw [scan,advance];split_ifs <;> simp [hj.ne]

theorem old_atom {j n : ℕ} (h : j<n) : j∈(scan n).atoms ↔ Atom j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|rfl
    · exact (past h).1.trans (ih h)
    · rfl

theorem at_step (n : ℕ) :
    n∈(scan (n+1)).atoms ∪ (scan (n+1)).skips ↔ Eligible n := by
  have a : n∉(scan n).atoms := fun h => (scan_bounds n).1 n h |>.2.false
  have s : n∉(scan n).skips := fun h => (scan_bounds n).2 n h |>.2.false
  rw [scan,advance]
  unfold Eligible
  split_ifs <;> simp_all

theorem eligible_mem {j n : ℕ} (hj : j<n) : j∈(scan n).atoms ∪ (scan n).skips ↔ Eligible j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|heq
    · simpa only [mem_union,(past h).1,(past h).2] using ih h
    · subst j;exact at_step n


theorem pair_eligible {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ap : ¬Atom p) (aq : ¬Atom q) :
    Eligible (p*q) := by
  refine ⟨by nlinarith [hp.two_le,hq.two_le],?_⟩
  intro a ha hd
  obtain ⟨h2,lt⟩ := (scan_bounds (p*q)).1 a ha
  have aa := (old_atom lt).mp ha
  obtain ⟨x,y,hx,hy,rfl⟩ := (Nat.dvd_mul.mp hd)
  rcases (Nat.dvd_prime hp).mp hx with rfl|rfl <;> rcases (Nat.dvd_prime hq).mp hy with rfl|rfl <;>
    simp_all

end OMA.S_oeis_a123929


namespace OMA.S_oeis_a123929
open Finset Filter




end OMA.S_oeis_a123929

namespace OMA.S_oeis_a123929
open Finset
noncomputable def mass (s : Finset ℕ) : ℝ := ∑ j∈s, (j:ℝ)⁻¹

theorem mass_nonneg (s : Finset ℕ) : 0 ≤ mass s := sum_nonneg (fun _ _ => by positivity)
theorem mass_mono {s t : Finset ℕ} (h : s⊆t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)
theorem mass_insert {n : ℕ} {s : Finset ℕ} (hn : n∉s) : mass (insert n s)=(n:ℝ)⁻¹+mass s := by simp [mass,hn]

theorem alt_balance (n : ℕ) : mass (scan n).skips-mass (scan n).atoms ≤
    (if (scan n).takeNext then 1 else 1-(n:ℝ)⁻¹) := by
  induction n with
  | zero => simp [scan,mass]
  | succ n ih =>
    have an : n∉(scan n).atoms := fun h => ((scan_bounds n).1 n h).2.false
    have sn : n∉(scan n).skips := fun h => ((scan_bounds n).2 n h).2.false
    by_cases nz : n=0
    · subst n;norm_num [scan,advance,allowed,mass]
    have monot : ((n+1:ℕ):ℝ)⁻¹ ≤ (n:ℝ)⁻¹ := by
      apply inv_anti₀ (by exact_mod_cast Nat.pos_of_ne_zero nz)
      exact_mod_cast Nat.le_succ n
    by_cases e : allowed (scan n) n <;> by_cases t : (scan n).takeNext=true <;>
      simp only [scan,advance,e,t,if_pos,if_neg,ite_true,ite_false,Bool.false_eq_true,
        mass_insert an,mass_insert sn] at * <;> linarith

theorem eligible_mass (n : ℕ) :
    mass ((scan n).atoms ∪ (scan n).skips) ≤ 2*mass (scan n).atoms+1 := by
  have he := alt_balance n
  have alt : mass (scan n).skips - mass (scan n).atoms ≤ 1 := by
    split at he
    · exact he
    · have : 0≤(n:ℝ)⁻¹ := by positivity
      linarith
  have eu := sum_union_inter (s₁:=(scan n).atoms) (s₂:=(scan n).skips) (f:=fun a:ℕ => (a:ℝ)⁻¹)
  have pos := mass_nonneg ((scan n).atoms∩(scan n).skips)
  change mass _ + mass _ = mass _ + mass _ at eu
  linarith

def skipPrimes (n : ℕ) := n.primesBelow.filter (fun p => ¬Atom p)
theorem skip_spec {n q : ℕ} : q∈skipPrimes n ↔ q<n ∧ q.Prime ∧ ¬Atom q := by
  simp [skipPrimes,Nat.mem_primesBelow, and_assoc]

theorem primes_split (n : ℕ) : mass n.primesBelow ≤ mass (scan n).atoms+mass (skipPrimes n) := by
  let sel := n.primesBelow.filter Atom
  have sub : sel ⊆ (scan n).atoms := by
    intro j hj
    obtain ⟨h,atj⟩ := mem_filter.mp hj
    exact (old_atom (Nat.mem_primesBelow.mp h).1).mpr atj
  have s := mass_mono sub
  have eq : mass sel+mass (skipPrimes n)=mass n.primesBelow :=
    sum_filter_add_sum_filter_not _ _ _
  linarith

private def tag (u : ℕ×ℕ) : Bool × ℕ := (decide (u.1≤u.2),u.1*u.2)
theorem semiprime_mass (n : ℕ) :
    (mass (skipPrimes n))^2 ≤ 2 * mass ((scan (n*n+1)).atoms ∪ (scan (n*n+1)).skips) := by
  classical
  let s := skipPrimes n
  let e := (scan (n*n+1)).atoms∪(scan (n*n+1)).skips
  let d := s ×ˢ s
  have inj : Set.InjOn tag (d:Set (ℕ×ℕ)) := by
    rintro ⟨a,b⟩ ab ⟨c,d'⟩ cd eq
    obtain ⟨a0,b0⟩ := mem_product.mp ab
    obtain ⟨c0,d0⟩ := mem_product.mp cd
    have ap := (skip_spec.mp a0).2.1
    have bp := (skip_spec.mp b0).2.1
    have cp := (skip_spec.mp c0).2.1
    have dp := (skip_spec.mp d0).2.1
    have same : a*b=c*d' := congrArg Prod.snd eq
    have ord : a≤b ↔ c≤d' := by simpa [tag] using congrArg Prod.fst eq
    have ad := ap.dvd_mul.mp (same ▸ dvd_mul_right a b : a∣c*d')
    rcases ad with ach|adh
    · have ac : a=c := (Nat.prime_dvd_prime_iff_eq ap cp).mp ach
      subst c
      have bd := Nat.eq_of_mul_eq_mul_left ap.pos same
      exact Prod.ext rfl bd
    · have ad : a=d' := (Nat.prime_dvd_prime_iff_eq ap dp).mp adh
      subst d'
      rw [mul_comm c a] at same
      have bc := Nat.eq_of_mul_eq_mul_left ap.pos same
      subst c
      have h : a=b := by omega
      simp [h]
  have subs : d.image tag ⊆ (univ:Finset Bool) ×ˢ e := by
    rintro z hz;obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨aa,bb⟩ := mem_product.mp h
    obtain ⟨an,ap,ax⟩ := skip_spec.mp aa
    obtain ⟨bn,bp,bx⟩ := skip_spec.mp bb
    exact mem_product.mpr ⟨mem_univ _,(eligible_mem (Nat.lt_succ_of_le (Nat.mul_le_mul an.le bn.le))).mpr
      (pair_eligible ap bp ax bx)⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun z:Bool×ℕ => (z.2:ℝ)⁻¹) subs
    (fun _ _ _ => by positivity)
  rw [sum_image inj,sum_product,sum_product] at h
  simpa [mass,s,d,e,tag,mul_inv_rev,← mul_sum,← sum_mul,pow_two,two_mul,add_comm] using h

end OMA.S_oeis_a123929

namespace OMA.S_oeis_a123929
open Real Finset

theorem log_tangent {x y : ℝ} (hx : 0<x) (hy : 0<y) : (y-x)/y ≤ log y-log x := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  rw [sub_div,div_self hy.ne']
  linarith

theorem loglog_step (n : ℕ) (hn : 2 ≤ n) :
    (1:ℝ)/((n+1)*log (n+1)) ≤ log (log (n+1))-log (log n) := by
  have pos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have en : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
  have pn : (0:ℝ)<n+1 := by positivity
  have ln := log_pos en
  have nl := log_pos (show (1:ℝ)<n+1 by linarith)
  have f := log_tangent pos pn
  have g := log_tangent ln nl
  have ff : 1/((n:ℝ)+1) ≤ log ((n:ℝ)+1)-log n := by convert f using 1;ring
  calc _ = (1/((n:ℝ)+1))/log ((n:ℝ)+1) := by rw [div_div]
       _ ≤ _ := (div_le_div_of_nonneg_right ff nl.le).trans g

theorem loglog_posmono {u v : ℕ} (hu:2 ≤ u) (huv:u≤v) :
    log (log (u:ℝ)) ≤ log (log (v:ℝ)) := by
  have h : (1:ℝ)<u := by exact_mod_cast (by omega : 1<u)
  apply log_le_log (log_pos h)
  exact log_le_log (by positivity) (by exact_mod_cast huv)

end OMA.S_oeis_a123929

namespace OMA.S_oeis_a123929
open Finset Real

theorem atom_rank {n j:ℕ} (hj : j∈(scan n).atoms) :
    atom (Nat.count Atom j+1)= j := by
  simp only [atom,Nat.add_sub_cancel]
  exact Nat.nth_count ((old_atom ((scan_bounds n).1 j hj).2).mp hj)

theorem mass_rank (n : ℕ) : mass (scan n).atoms ≤ ∑i∈range n,((atom (i+1):ℕ):ℝ)⁻¹ := by
  let s := (scan n).atoms
  let idx := Nat.count Atom
  let w := fun i : ℕ => ((atom (i+1):ℕ):ℝ)⁻¹
  have inj : Set.InjOn idx (s:Set ℕ) := by
    intro i hi j hj eq
    have hh := congrArg (fun k:ℕ => atom (k+1)) eq
    change atom (Nat.count Atom i+1)=atom (Nat.count Atom j+1) at hh
    rwa [atom_rank hi,atom_rank hj] at hh
  have sub : s.image idx ⊆ range n := by
    rintro i hi;obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.count_le (p:=Atom)).trans_lt ((scan_bounds n).1 j hj).2)
  have h := sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun _ _ _ => by dsimp [w];positivity)
  rw [sum_image inj] at h
  change mass s ≤ _
  calc _ = ∑ j∈s,w (idx j) := by
           apply sum_congr rfl;intro j hj
           dsimp only [w,idx];rw [atom_rank hj]
       _ ≤ _ := h

theorem mass_upper {c : ℝ} (hc : 0<c) (h : ∀ᶠ n:ℕ in Filter.atTop,
    c*(n:ℝ)*log n ≤ atom n) :
    ∃ C:ℝ, ∀ᶠ n:ℕ in Filter.atTop, mass (scan n).atoms ≤ C+c⁻¹*log (log n) := by
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp h
  let k := max K 2
  let S := fun n:ℕ => ∑i∈range n, ((atom (i+1):ℕ):ℝ)⁻¹
  refine ⟨S k-c⁻¹*log (log k),Filter.eventually_atTop.mpr ⟨k,?_⟩⟩
  intro n hn
  apply (mass_rank n).trans
  change S n ≤ _
  induction n,hn using Nat.le_induction with
  | base => linarith
  | succ n hn ih =>
    have h2 : 2≤n := (le_max_right K 2).trans hn
    have hpos : (0:ℝ) < n+1 := by positivity
    have lpos : 0<log ((n:ℝ)+1) := log_pos (by exact_mod_cast (show 1<n+1 by omega))
    have hp : 0<c*((n:ℝ)+1)*log ((n:ℝ)+1) := mul_pos (mul_pos hc hpos) lpos
    have low := hK (n+1) (by have := (le_max_left K 2).trans hn;omega)
    simp only [Nat.cast_add_one] at low
    have inv := inv_anti₀ hp low
    have step := mul_le_mul_of_nonneg_left (loglog_step n h2) (inv_nonneg.mpr hc.le)
    have eq : (c*((n:ℝ)+1)*log ((n:ℝ)+1))⁻¹ = c⁻¹*(1/(((n:ℝ)+1)*log ((n:ℝ)+1))) := by simp [one_div,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm]
    rw [eq] at inv
    have e : S (n+1)=S n+((atom (n+1):ℕ):ℝ)⁻¹ := sum_range_succ _ _
    rw [e,Nat.cast_add_one]
    linarith [inv.trans step]

end OMA.S_oeis_a123929

namespace OMA.S_oeis_a123929
open Filter Real Finset

theorem loglog_square (n:ℕ) (hn:2≤n) :
    log (log ((n*n+1:ℕ):ℝ)) ≤ log (log (n:ℝ))+log 3 := by
  have hpos : 0<log (n:ℝ) := log_pos (by exact_mod_cast (by omega : 1<n))
  have hm : n*n+1 ≤ n^3 := by nlinarith [Nat.mul_le_mul_left (n*n) hn,show 1≤n*n by nlinarith]
  calc _ ≤ log (log ((n^3:ℕ):ℝ)) := loglog_posmono (by nlinarith) hm
       _ = _ := by simp only [Nat.cast_pow,Real.log_pow];rw [Real.log_mul (by norm_num) hpos.ne'];ring

theorem obstruction_of_euler (D:ℝ)
    (euler : ∀ᶠ n:ℕ in atTop, log (log (n:ℝ))-D ≤ mass n.primesBelow)
    (c:ℝ) (hc : 1<c) :
    ∀ M:ℕ, ∃ n≥M, (atom n:ℝ)<c*(n:ℝ)*log n := by
  intro M
  by_contra! bad
  have cpos : 0<c := by linarith
  have hx := eventually_atTop.mpr ⟨M,bad⟩
  obtain ⟨C,hC⟩ := mass_upper cpos hx
  obtain ⟨K,hK⟩ := eventually_atTop.mp hC
  let k : ℝ := c⁻¹
  let d := 1-k
  have kp : 0<k := inv_pos.mpr cpos
  have dp : 0<d := by
    change 0<1-c⁻¹
    have h := (inv_lt_one₀ cpos).mpr hc
    linarith
  let B := (4*k+1)/d
  have bp : 0<B := div_pos (by linarith) dp
  have bd : B*d=4*k+1 := div_mul_cancel₀ _ dp.ne'
  have tu : Tendsto (fun n:ℕ => log (log (n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have t1 := tu.eventually_ge_atTop ((B+C+D)/d)
  have t2 := tu.eventually_ge_atTop (B*(C+D)+4*C+4*k*log 3+3)
  obtain ⟨n,hn,hK',pe,h1,h2⟩ := (eventually_ge_atTop 2 |>.and
    ((eventually_ge_atTop K).and (euler.and (t1.and t2)))).exists
  let t := log (log (n:ℝ))
  let z := mass (skipPrimes n)
  have sam := hK n hK'
  have pls := primes_split n
  have lower : d*t-C-D≤z := by dsimp [d,k,t,z];linarith
  have ge : B ≤ z := by
    have ht := (div_le_iff₀ dp).mp h1
    change B+C+D ≤ t*d at ht
    nlinarith [lower]
  have qs := semiprime_mass n
  have e := eligible_mass (n*n+1)
  have au := hK (n*n+1) (by nlinarith)
  have lt := loglog_square n hn
  have ul : z^2 ≤ 4*C+4*k*(t+log 3)+2 := by
    change mass (scan (n*n+1)).atoms ≤ C+k*_ at au
    change _ ≤ t+log 3 at lt
    change z^2 ≤ _ at qs
    linarith [mul_le_mul_of_nonneg_left lt kp.le]
  have g1 : B*(d*t-C-D)≤B*z := mul_le_mul_of_nonneg_left lower bp.le
  have g2 : B*z≤z^2 := by nlinarith [mul_le_mul_of_nonneg_right ge (bp.le.trans ge)]
  change B*(C+D)+4*C+4*k*log 3+3 ≤ t at h2
  nlinarith [congrArg (fun x:ℝ => x*t) bd]

end OMA.S_oeis_a123929

namespace OMA.S_oeis_a123929
open Real Filter


theorem exclude_rate {c : ℝ} (hc : 1<c) (ob : ∀d:ℝ, 1<d → ∀M:ℕ, ∃n≥M,
    (atom n:ℝ)<d*(n:ℝ)*log n) :
    ¬ Tendsto normalized atTop (nhds c) := by
  intro h
  let d := (c+1)/2
  have lo : 1<d := by dsimp [d];linarith
  have hi : d<c := by dsimp [d];linarith
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.eventually_const_lt hi)
  obtain ⟨n,hn,err⟩ := ob d lo (max 2 K)
  have nn : 2 ≤ n := (le_max_left 2 K).trans hn
  have kn := hK n ((le_max_right 2 K).trans hn)
  have on : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
  have pos := mul_pos (lt_trans zero_lt_one on) (log_pos on)
  have rr := (lt_div_iff₀ pos).mp kn
  linarith only [rr,err]

end OMA.S_oeis_a123929

namespace OMA.S_oeis_a123929
open Filter Real



end OMA.S_oeis_a123929

namespace OMA.S_oeis_a123929
open Filter Real

end OMA.S_oeis_a123929

namespace OMA.S_oeis_a123929
open Finset





end OMA.S_oeis_a123929

namespace OMA.S_oeis_a123929
open Finset Real

private noncomputable def recip : ℕ →* ℝ where
  toFun n := (n:ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_comm]
private theorem recip_unit {p:ℕ} (h:p.Prime) : ‖recip p‖<1 := by
  change ‖(p:ℝ)⁻¹‖<1
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_lt_one₀ (by exact_mod_cast h.pos)]
  exact_mod_cast h.one_lt

theorem factored_upper (S P : Finset ℕ) (hp : ∀q∈P,q.Prime)
    (hh : ∀n∈S,n∈Nat.factoredNumbers P) :
    mass S ≤ ∏q∈P,(1-(q:ℝ)⁻¹)⁻¹ := by
  classical
  have e := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=recip) (fun h => recip_unit h) P).2
  have filter : P.filter Nat.Prime=P := filter_eq_self.mpr hp
  rw [filter] at e
  let ι : (↥S) ↪ Nat.factoredNumbers P :=
    ⟨fun k => ⟨k.val,hh k.val k.property⟩,fun a b h => Subtype.ext (congrArg (fun z:Nat.factoredNumbers P => z.val) h)⟩
  have u := e.summable.sum_le_tsum (Finset.univ.map ι) (fun _ _ => by change 0 ≤ (_:ℝ)⁻¹;positivity)
  rw [e.tsum_eq,sum_map] at u
  change (∑ k:↥S,(k.val:ℝ)⁻¹) ≤ ∏ q∈P,(1-(q:ℝ)⁻¹)⁻¹ at u
  simpa [mass, ← Finset.sum_attach S (fun k => (k:ℝ)⁻¹)] using u


end OMA.S_oeis_a123929

namespace OMA.S_oeis_a123929
open Filter Real

end OMA.S_oeis_a123929

namespace OMA.S_oeis_a123929
open Real Finset Filter

/-- A finite Euler product gives a one-sided form of Mertens' estimate. -/
theorem euler_estimate : ∃ D:ℝ, ∀ᶠ n:ℕ in atTop,
    log (log (n:ℝ))-D ≤ mass n.primesBelow := by
  let sq (n:ℕ) : ℝ := ((n:ℝ)^2)⁻¹
  have summ : Summable sq := Real.summable_nat_pow_inv.mpr (by decide : 1<2)
  refine ⟨2*(∑' n:ℕ,sq n),?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  let P := n.primesBelow
  have fac := factored_upper (Icc 1 (n-1)) P (fun p hp => Nat.prime_of_mem_primesBelow hp)
    (by
      intro k hk
      obtain ⟨kp,kn⟩ := mem_Icc.mp hk
      refine Nat.mem_factoredNumbers_iff_forall_le.mpr ⟨by omega,?_⟩
      intro p pk pp _
      exact Nat.mem_primesBelow.mpr ⟨by omega,pp⟩)
  have ha := log_add_one_le_harmonic (n-1)
  rw [show n-1+1=n by omega,harmonic_eq_sum_Icc] at ha
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  have hp : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
  have lhs := log_le_log (log_pos hp) (ha.trans fac)
  have pr {p:ℕ} (ph:p∈P) : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primesBelow ph).two_le
  have pos {p:ℕ} (ph:p∈P) : 0<1-(p:ℝ)⁻¹ := by
    rw [sub_pos,inv_lt_one₀ (by linarith [pr ph])]
    linarith [pr ph]
  rw [log_prod (fun p ph => inv_ne_zero (pos ph).ne')] at lhs
  have per (p:ℕ) (ph:p∈P) : log (1-(p:ℝ)⁻¹)⁻¹ ≤ (p:ℝ)⁻¹+2*sq p := by
    have d : (0:ℝ)<p-1 := by linarith [pr ph]
    have pn : (0:ℝ)<p := by linarith
    apply (log_le_sub_one_of_pos (inv_pos.mpr (pos ph))).trans
    rw [show (1-(p:ℝ)⁻¹)⁻¹-1=1/((p:ℝ)-1) by field_simp [pn.ne',d.ne'];ring]
    dsimp only [sq]
    apply sub_le_iff_le_add'.mp
    rw [show 1/((p:ℝ)-1)-(p:ℝ)⁻¹=1/((p:ℝ)*(p-1)) by field_simp [pn.ne',d.ne'];ring]
    rw [← div_eq_mul_inv,div_le_div_iff₀ (mul_pos pn d) (sq_pos_of_pos pn)]
    nlinarith [mul_nonneg pn.le (sub_nonneg.mpr (pr ph))]
  have bound := lhs.trans (sum_le_sum per)
  rw [sum_add_distrib,←mul_sum] at bound
  have tail := summ.sum_le_tsum P (fun p _ => show 0≤((p:ℝ)^2)⁻¹ by positivity)
  change _ ≤ ∑ p∈P,(p:ℝ)⁻¹
  linarith
end OMA.S_oeis_a123929

namespace OMA.S_oeis_a123929
open Filter Real

/-- Every coefficient above 1 is undershot infinitely often. -/
theorem arbitrarily_below (c : ℝ) (hc : 1<c) (M : ℕ) :
    ∃ n≥M, (atom n:ℝ)<c*(n:ℝ)*log n := by
  obtain ⟨D,hD⟩ := euler_estimate
  exact obstruction_of_euler D hD c hc M


theorem no_limit_above_one {c : ℝ} (hc : 1<c) :
    ¬ Tendsto normalized atTop (nhds c) := exclude_rate hc arbitrarily_below

end OMA.S_oeis_a123929

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a123929.main) := by
  rintro ⟨c,hc,h⟩
  exact OMA.S_oeis_a123929.no_limit_above_one hc h
