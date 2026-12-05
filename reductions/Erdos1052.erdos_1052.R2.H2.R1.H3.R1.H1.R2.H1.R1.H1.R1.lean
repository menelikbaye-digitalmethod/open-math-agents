import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R1

/-!
# First primes in the coprime power-of-three balance
Credit: @kunyoungparkk. The parent is @usjpin's #70021, including its previously
observed a=8 example. The root-capacity argument follows @jakubkrcmar (#46273,
#69270) and its presentation by @UlteriorAI (#93629), building on @ubuwaits's
support accounting and S. W. Graham's chain bound (Fibonacci Quarterly 27, 1989).
Graham's result is available through @adammcarter's formalization in the parent chain.

At e=2 the only pair is k=4, a=8. For a≥24 the gain lies between
(9/8)·2^24/(2^24+1) and 9/8. The kernel checks a finite search over the least
remaining prime. Each non-Mersenne terminal consumes one prime factor of the
remaining donor product D. The total reciprocal loss of Mersenne terminals is
at most 4/(p+1) when the least prime is p. These estimates bound the next prime,
even with arbitrarily many remaining factors. The test list discards composites
by exhibiting proper divisors. Every prime passes.

For e≥3 and a≥k+2 the least prime is at most (8+4e)3^e. Its shift is a power
of two times a power of three. Cancel the common part of the shift and 3^e.
H1 and H2 ask for finiteness at a fixed least prime in the pure and mixed cases.
Adding that prime back recovers the canonical support by #45166.
-/


namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R1_H1_R1

open Finset

open scoped ArithmeticFunction.Omega

open ArithmeticFunction

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R1

namespace Core19181Capacity
/- The criterion holds for any collection of roots, including the full
canonical root set. It places a joint bound on their multiplicities. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem root_family_dvd {R L : Finset ℕ} {D : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hL : L ⊆ R)
    (hroot : ∀ q ∈ L, ∀ r ∈ R, ¬ r ∣ q+1) :
    (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D := by
  have hd := (Finset.prod_dvd_prod_of_subset L R (fun q : ℕ => ordCompl[2] (q+1)) hL).trans hcap
  have hcop : (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q).Coprime (∏ r ∈ R, r) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    refine ((hR r hr).coprime_iff_not_dvd.mpr ?_).symm
    intro h
    exact hroot q hq r hr (h.trans (Nat.ordCompl_dvd (q+1) 2))
  exact hcop.dvd_of_dvd_mul_right hd

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem root_dvd {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D := by
  have hs : ({q} : Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr hq
  have hd := root_family_dvd hcap hR hs (by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hroot)
  simpa only [Finset.prod_singleton] using hd

/- Every true root is among the forms 2^b*d−1 with d dividing the
state's donor product. The exponent and odd divisor here are canonical. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem root_form {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hq : q ∈ R)
    (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    1 ≤ (q+1).factorization 2 ∧ (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D ∧
    q+1 = 2^(q+1).factorization 2 * (fun q : ℕ => ordCompl[2] (q+1)) q := by
  have hodd := (hR q hq).1.eq_two_or_odd.resolve_left (hR q hq).2
  have heven : 2 ∣ q+1 := by omega
  refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) heven,
    root_dvd hcap (fun p h => (hR p h).1) hq hroot, ?_⟩
  exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm

/- Reflect a present-root update when the enumeration has produced a
factorization of the donor list into the used and unused factors. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem take_root {R : Finset ℕ} {D D' q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hq : q ∈ R) (hsplit : D = (fun q : ℕ => ordCompl[2] (q+1)) q * D') :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (R.erase q) (D'*q) := by
  have hd : (fun q : ℕ => ordCompl[2] (q+1)) q * (∏ r ∈ R.erase q, (fun q : ℕ => ordCompl[2] (q+1)) r) ∣
      (fun q : ℕ => ordCompl[2] (q+1)) q * ((D'*q) * ∏ r ∈ R.erase q, r) := by
    change (∏ r ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) r) ∣ D * (∏ r ∈ R, r) at hcap
    rw [← Finset.mul_prod_erase R (fun q : ℕ => ordCompl[2] (q+1)) hq,
      ← Finset.mul_prod_erase R (fun r : ℕ => r) hq, hsplit] at hcap
    simpa only [Nat.mul_assoc] using hcap
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)) hd


end Core19181Capacity
namespace Core19181Reflection

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052 (B_step one_add_le_B path_bound two_mul_le)

/- All residual abundance is bounded by the canonical root weights. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem root_product {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q) :
    (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1 + (fun q : ℕ => 2 / ((q:ℚ)-1)) q) := by
  classical
  let B := fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)
  let g := fun (q : ℕ) => if h : ∃ r ∈ R, r ∣ q+1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ R, r ∣ q+1) : g q ∈ R ∧ g q ∣ q+1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ R) : g q ∣ q+1 := by
    by_cases h : ∃ r ∈ R, r ∣ q+1
    · exact (spec h).2
    · have hz : 0 ∈ R := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hp 0 hz).1).elim
  have grow {p : ℕ} (hp' : p ∈ R) (hg : g p ∈ R) : 2*g p ≤ p+1 :=
    two_mul_le (hp _ hg).1 (hp _ hg).2 (hp _ hp').1 (hp _ hp').2 (edge hg)
  have hr := path_bound g B R.card R rfl (fun p h => (hp p h).1.pos)
    (fun p h hg => by have := grow h hg; have := (hp _ hg).1.two_le; omega)
    (fun p h r hr hg he => uniq _ hg p h r hr (edge hg) (by rw [he]; exact edge (he ▸ hg)))
    (fun p h => one_add_le_B (hp p h).1.two_le)
    (fun p h hg => B_step (hp _ hg).1.two_le (grow h hg))
  have hset : R.filter (fun q => g q ∉ R) = (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun r hr hd => hg (spec ⟨r,hr,hd⟩).1⟩
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun he => hg (g q) he (edge he)⟩
  rw [hset] at hr
  refine hr.trans (le_of_eq (Finset.prod_congr rfl ?_))
  intro q hq
  have hqp := hp q (Finset.mem_filter.mp hq).1
  have hv : (1:ℚ) < q := by exact_mod_cast hqp.1.one_lt
  dsimp only [B]
  field_simp [ne_of_gt (sub_pos.mpr hv)] <;> ring
end Core19181Reflection
namespace Sparse139

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem unique_consumers {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
    (capacity : (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D*∏ q ∈ R,q) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
  intro r hR p hp q hq hd he
  by_contra hne
  have hprime := (hr r hR).1
  have h2 : ¬2 ∣ r := fun h =>
    (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
  have hsub : ({p,q} : Finset ℕ) ⊆ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have hpair : (fun q : ℕ => ordCompl[2] (q+1)) p*(fun q : ℕ => ordCompl[2] (q+1)) q ∣ ∏ v ∈ R,(fun q : ℕ => ordCompl[2] (q+1)) v := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => ordCompl[2] (q+1)) hsub
    simpa only [Finset.prod_pair hne] using h
  have rr : r*r ∣ D*∏ v ∈ R,v :=
    ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
      (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
  rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
  have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
  rcases hprime.dvd_mul.mp leftover with h | h
  · exact (hr r hR).2.2 h
  · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
    exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm
end Sparse139

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem remaining_mass {R : Finset ℕ} {D x : ℕ} (hD : D≠0)
    (hcap : (∏p∈R,ordCompl[2] (p+1)) ∣ D*∏p∈R,p) (hr : ∀p∈R,p.Prime ∧ p≠2 ∧ ¬p∣D) (floor : ∀p∈R,x≤p) :
    (1-(4+2*(Ω D:ℚ))/(x+1))*(∏p∈R,(1+1/(p:ℚ)))≤1 := by
  let odd (p : ℕ) := ordCompl[2] (p+1)

  let cap (S : Finset ℕ) (D : ℕ) := (∏p∈S,odd p) ∣ D*∏p∈S,p

  let gain (p : ℕ) : ℚ := 1+1/(p:ℚ)

  let mass (S : Finset ℕ) : ℚ := ∏p∈S,gain p

  let loss (p : ℕ) : ℚ := 2/((p:ℚ)+1)
  have double_tail (T : Finset ℕ) (y : ℕ) (hy : 0<y)
      (floor : ∀p∈T,y≤p+1) (pure : ∀p∈T,∃ i : ℕ,p+1=2^i) :
      ∑p∈T,loss p ≤ 4/(y:ℚ) := by
    induction T using Finset.strongInductionOn generalizing y
    rename_i T ih
    by_cases ne : T.Nonempty
    · let q := T.min' ne
      have hq : q∈T := T.min'_mem ne
      have nx (r : ℕ) (hr : r∈T.erase q) : 2*(q+1)≤r+1 := by
        have mem := mem_of_mem_erase hr
        have lt : q<r := lt_of_le_of_ne (T.min'_le r mem) (ne_of_mem_erase hr).symm
        obtain ⟨i,hi⟩ := pure q hq
        obtain ⟨j,hj⟩ := pure r mem
        have ij : i<j := by by_contra! bad; have := Nat.pow_le_pow_right (by decide : 0<2) bad; omega
        have bound := Nat.pow_le_pow_right (by decide : 0<2) ij
        change 2^(i+1)≤2^j at bound
        rw [pow_succ] at bound; omega
      have ht := ih (T.erase q) (T.erase_ssubset hq) (2*(q+1)) (by positivity) nx
        (fun r h => pure r (mem_of_mem_erase h))
      have fy : (y:ℚ) ≤ q+1 := by exact_mod_cast floor q hq
      have yp : (0:ℚ)<y := by exact_mod_cast hy
      rw [←add_sum_erase T _ hq]; push_cast at ht
      calc _ ≤ 2/((q:ℚ)+1)+4/(2*(q+1)) := add_le_add le_rfl ht
           _ = 4/((q:ℚ)+1) := by field_simp [show (q:ℚ)+1≠0 by positivity]; ring
           _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) yp]; linarith
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp; positivity

  have atom_count {T : Finset ℕ} {D : ℕ} (hD : D≠0) (dv : (∏q∈T,odd q) ∣ D)
      (nz : ∀q∈T,1<odd q) : T.card≤Ω D := by
    obtain ⟨r,hr⟩ := dv
    have nr : r≠0 := by intro h; simp [h] at hr; contradiction
    have np : ∀S : Finset ℕ,(∏q∈S,odd q) ≠ 0 := fun S => prod_ne_zero_iff.mpr
      (fun q _ => (Nat.ordCompl_pos 2 (by omega : q+1≠0)).ne')
    have hl : T.card≤Ω (∏q∈T,odd q) := by
      clear hr nr hD
      induction T using Finset.induction_on with
      | empty => simp
      | insert q S hs ih =>
        rw [card_insert_of_notMem hs,prod_insert hs,cardFactors_mul (by exact (Nat.ordCompl_pos 2 (by omega : q+1≠0)).ne') (np S)]
        have := cardFactors_pos_iff_one_lt.mpr (nz q (mem_insert_self ..))
        have := ih (fun p h => nz p (mem_insert_of_mem h))
        omega
    rw [hr,cardFactors_mul (np T) nr]; omega

  have loss_product (S : Finset ℕ) (h : ∀p∈S,2≤p) :
      1-∑p∈S,loss p ≤ ∏p∈S,(1-loss p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S hp ih =>
      have pos : 0≤loss p := by unfold loss; positivity
      have up : loss p≤1 := by
        have hv : (2:ℚ)≤p := by exact_mod_cast h p (mem_insert_self ..)
        unfold loss; rw [div_le_one (by positivity)]; linarith
      have pr := ih (fun q hq => h q (mem_insert_of_mem hq))
      have nn : 0≤∑q∈S,loss q := sum_nonneg fun q _ => by unfold loss; positivity
      rw [sum_insert hp,prod_insert hp]
      nlinarith [mul_le_mul_of_nonneg_left pr (sub_nonneg.mpr up),mul_nonneg pos nn]

  have residual_bound {R : Finset ℕ} {D x : ℕ} (hD : D≠0)
      (hcap : cap R D) (hr : ∀p∈R,p.Prime ∧ p≠2 ∧ ¬p∣D) (floor : ∀p∈R,x≤p) :
      (1-(4+2*(Ω D:ℚ))/(x+1))*mass R≤1 := by
    classical
    let Q := R.filter fun q => ∀p∈R,¬p∣q+1
    let A := Q.filter fun q => odd q=1
    let E := Q.filter fun q => ¬odd q=1
    have subQ : Q⊆R := filter_subset ..
    have subE : E⊆Q := filter_subset ..
    have subA : A⊆Q := filter_subset ..
    have price := Core19181Capacity.root_family_dvd hcap (fun p h => (hr p h).1)
      (subE.trans subQ) (fun p h => (mem_filter.mp (subE h)).2)
    have ct := atom_count hD price (fun q h => by
      have n := (mem_filter.mp h).2
      have z : 0<odd q := Nat.ordCompl_pos 2 (by omega); omega)
    have pa (q : ℕ) (h : q∈A) : ∃i : ℕ,q+1=2^i := by
      have e := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
      have h1 : ordCompl[2] (q+1)=1 := (mem_filter.mp h).2
      rw [h1,mul_one] at e
      exact ⟨_,e.symm⟩
    have a := double_tail A (x+1) (by omega) (fun p h => by have := floor p (subQ (subA h)); omega) pa
    push_cast at a
    have e : (∑q∈E,loss q)≤(Ω D:ℚ)*(2/(x+1)) := by
      calc _ ≤ ∑ _q∈E,(2:ℚ)/(x+1) := by
             apply sum_le_sum; intro q h
             have l : (x:ℚ)≤q := by exact_mod_cast floor q (subQ (subE h))
             unfold loss; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
           _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (show (E.card:ℚ)≤Ω D by exact_mod_cast ct) (by positivity : 0≤(2:ℚ)/(x+1))
    have sp := sum_filter_add_sum_filter_not Q (fun q => odd q=1) loss
    change (∑q∈A,loss q)+(∑q∈E,loss q)=_ at sp
    have bound : (∑q∈Q,loss q) ≤ (4+2*(Ω D:ℚ))/(x+1) := by rw [←sp]; exact (add_le_add a e).trans_eq (by ring)
    let w := fun q : ℕ => 1+2/((q:ℚ)-1)
    have tree : mass R ≤ ∏q∈Q,w q := Core19181Reflection.root_product
      (fun p h => ⟨(hr p h).1,(hr p h).2.1⟩) (Sparse139.unique_consumers hr hcap)
    have Tpos (q : ℕ) (h : q∈Q) : (1:ℚ)<q := by exact_mod_cast (hr _ (subQ h)).1.one_lt
    have nonneg : 0≤∏q∈Q,w q := prod_nonneg fun q h => by dsimp [w]; have := Tpos q h; positivity
    have mg : 0 ≤ mass R := prod_nonneg (fun p _ => by unfold gain; positivity)
    by_cases bad : (1-(4+2*(Ω D:ℚ))/(x+1))<0
    · exact (mul_nonpos_of_nonpos_of_nonneg bad.le mg).trans zero_le_one
    have inv : (∏q∈Q,(1-loss q))*(∏q∈Q,w q)=1 := by
      rw [←prod_mul_distrib]; apply prod_eq_one
      intro q h; dsimp [w,loss]; have := Tpos q h
      field_simp [show (q:ℚ)-1≠0 by linarith,show (q:ℚ)+1≠0 by linarith]; ring
    have f := loss_product Q (fun p h => (hr p (subQ h)).1.two_le)
    exact (mul_le_mul_of_nonneg_left tree (le_of_not_gt bad)).trans
      ((mul_le_mul_of_nonneg_right (show 1-(4+2*(Ω D:ℚ))/(x+1)≤∏q∈Q,(1-loss q) by linarith) nonneg).trans_eq inv)
  exact residual_bound hD hcap hr floor

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem shift_capacity {S : Finset ℕ} {h u D : ℕ} (hD : Odd D) (hp : ∀p∈S,p.Prime ∧ p≠2)
    (bal : u*(∏p∈S,(1+p))=2^h*D*∏p∈S,p) : (∏p∈S,ordCompl[2] (p+1)) ∣ D*∏p∈S,p := by
  let odd (p : ℕ) := ordCompl[2] (p+1)

  let cap (S : Finset ℕ) (D : ℕ) := (∏p∈S,odd p) ∣ D*∏p∈S,p

  let gain (p : ℕ) : ℚ := 1+1/(p:ℚ)

  let mass (S : Finset ℕ) : ℚ := ∏p∈S,gain p

  let loss (p : ℕ) : ℚ := 2/((p:ℚ)+1)
  have initial_cap {S : Finset ℕ} {h u D : ℕ} (hD : Odd D) (hp : ∀p∈S,p.Prime ∧ p≠2)
      (bal : u*(∏p∈S,(1+p))=2^h*D*∏p∈S,p) : cap S D := by
    have strip {m : ℕ} (o : Odd m) : ordCompl[2] m=m :=
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd m Nat.prime_two).mpr
        (.inr (fun d => Nat.not_even_iff_odd.mpr o (even_iff_two_dvd.mpr d)))
    have os : Odd (∏p∈S,p) := by
      apply Nat.not_even_iff_odd.mp
      intro he
      obtain ⟨p,hm,d⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun p:ℕ=>p)).mp (even_iff_two_dvd.mp he)
      exact (hp p hm).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p hm).1).mp d).symm
    have osum (F : Finset ℕ) : ordCompl[2](∏p∈F,(1+p)) = ∏p∈F,odd p := by
      induction F using Finset.induction_on with
      | empty => simp
      | insert p F nh ih => rw [prod_insert nh,prod_insert nh,Nat.ordCompl_mul,ih]; simp [odd,Nat.add_comm 1]
    have e := congrArg (fun x:ℕ => ordCompl[2] x) bal
    rw [Nat.mul_assoc (2^h),Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,strip (hD.mul os),Nat.ordCompl_mul,osum] at e
    unfold cap; rw [←e]; exact dvd_mul_left _ _
  exact initial_cap hD hp bal

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem exact_gain {a e k : ℕ} {T : Finset ℕ} (ka : k≤a) (hk : 1≤k) (hp : ∀p∈T,0<p)
    (bal : (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*3^e*∏p∈T,p) :
    ((2:ℚ)^a+1)*(∏p∈T,(1+1/(p:ℚ))) * 2^(k-1)=2^a*3^e := by
  let odd (p : ℕ) := ordCompl[2] (p+1)

  let cap (S : Finset ℕ) (D : ℕ) := (∏p∈S,odd p) ∣ D*∏p∈S,p

  let gain (p : ℕ) : ℚ := 1+1/(p:ℚ)

  let mass (S : Finset ℕ) : ℚ := ∏p∈S,gain p

  let loss (p : ℕ) : ℚ := 2/((p:ℚ)+1)
  have gain_ratio {a e k : ℕ} {T : Finset ℕ} (ka : k≤a) (hk : 1≤k) (hp : ∀p∈T,0<p)
      (bal : (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*3^e*∏p∈T,p) :
      ((2:ℚ)^a+1)*mass T * 2^(k-1)=2^a*3^e := by
    have den : 0<(∏p∈T,(p:ℚ)) := prod_pos (fun p h => by exact_mod_cast hp p h)
    have he : mass T*(∏p∈T,(p:ℚ))=∏p∈T,(1+(p:ℚ)) := by
      unfold mass; rw [←prod_mul_distrib]; apply prod_congr rfl
      intro p h; unfold gain; field_simp [show (p:ℚ)≠0 by exact_mod_cast (hp p h).ne']; ring
    have eq : ((2:ℚ)^a+1)*(∏p∈T,(1+(p:ℚ)))=2^(a+1-k)*3^e*∏p∈T,(p:ℚ) := by
      have h := congrArg (fun z : ℕ => (z:ℚ)) bal
      push_cast at h
      exact h
    rw [←he,←mul_assoc] at eq
    have t := (mul_left_inj' den.ne').mp eq
    rw [t]; calc _ = (2:ℚ)^(a+1-k)*2^(k-1)*3^e := by ring
                 _ = _ := by rw [←pow_add,show a+1-k+(k-1)=a by omega]
  exact gain_ratio ka hk hp bal

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem nine_height {a : ℕ} {T : Finset ℕ} (ha : 24≤a)
    (hp : ∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣(3:ℕ)^2)
    (bal : (2^a+1)*(∏p∈T,(1+p))=2^(a+1-4)*3^2*∏p∈T,p) : False := by
  let odd (p : ℕ) := ordCompl[2] (p+1)

  let cap (S : Finset ℕ) (D : ℕ) := (∏p∈S,odd p) ∣ D*∏p∈S,p

  let gain (p : ℕ) : ℚ := 1+1/(p:ℚ)

  let mass (S : Finset ℕ) : ℚ := ∏p∈S,gain p

  let loss (p : ℕ) : ℚ := 2/((p:ℚ)+1)
  have residual_bound {R : Finset ℕ} {D x : ℕ} (hD : D≠0)
      (hcap : cap R D) (hr : ∀p∈R,p.Prime ∧ p≠2 ∧ ¬p∣D) (floor : ∀p∈R,x≤p) :
      (1-(4+2*(Ω D:ℚ))/(x+1))*mass R≤1 := remaining_mass hD hcap hr floor
  have initial_cap {S : Finset ℕ} {h u D : ℕ} (hD : Odd D) (hp : ∀p∈S,p.Prime ∧ p≠2)
      (bal : u*(∏p∈S,(1+p))=2^h*D*∏p∈S,p) : cap S D := shift_capacity hD hp bal
  have gain_ratio {a e k : ℕ} {T : Finset ℕ} (ka : k≤a) (hk : 1≤k) (hp : ∀p∈T,0<p)
      (bal : (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*3^e*∏p∈T,p) :
      ((2:ℚ)^a+1)*mass T * 2^(k-1)=2^a*3^e := exact_gain ka hk hp bal
  let splits (ds : List ℕ) : List (ℕ × List ℕ) :=
    ds.foldr (fun p acc =>
      acc.map (fun z => (p*z.1,z.2)) ++ acc.map (fun z => (z.1,p::z.2))) [(1,[])]

  have splits_full {v : ℕ} (ds : List ℕ) (ps : ∀p∈ds,Nat.Prime p) (dv : v∣ds.prod) :
      ∃ rs,(v,rs)∈splits ds ∧ ds.prod=v*rs.prod ∧ ∀p∈rs,p∈ds := by
    induction ds generalizing v with
    | nil => have ev : v=1 := Nat.dvd_one.mp dv; subst v; exact ⟨[],by simp [splits]⟩
    | cons p ds ih =>
      obtain ⟨z,w,hz,hw,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (show v∣p*ds.prod from dv)
      obtain ⟨rs,hm,hd,hs⟩ := ih (fun q h => ps q (List.mem_cons_of_mem _ h)) hw
      rcases (Nat.dvd_prime (ps p (by simp))).mp hz with one|all
      · subst z; simp only [one_mul] at eq; subst v
        refine ⟨p::rs,?_,by simp [hd]; ring,?_⟩
        · change (_,_) ∈ _ ++ _
          exact List.mem_append_right _ (List.mem_map.mpr ⟨(w,rs),hm,rfl⟩)
        · intro q h; simp only [List.mem_cons] at h ⊢; exact h.imp_right (hs q)
      · subst z; subst v
        refine ⟨rs,?_,by simp [hd,mul_assoc],fun q h => List.mem_cons_of_mem _ (hs q h)⟩
        change (_,_)∈ _ ++ _
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(w,rs),hm,rfl⟩)

  have omega_list (ds : List ℕ) (ps : ∀p∈ds,Nat.Prime p) : Ω ds.prod=ds.length := by
    induction ds with
    | nil => simp
    | cons p ds ih =>
      have hp := ps p (by simp)
      have rest (q) (h : q∈ds) := ps q (List.mem_cons_of_mem _ h)
      have h0 : ds.prod≠0 := List.prod_ne_zero (by intro h; exact (rest 0 h).ne_zero rfl)
      simp [ArithmeticFunction.cardFactors_mul hp.ne_zero h0,ArithmeticFunction.cardFactors_apply_prime hp,ih rest, Nat.add_comm]

  let limit (L g : ℚ) (s : ℕ) : ℕ := ⌊(4+2*(s:ℚ))*L/(L-g)⌋₊

  let passes (p : ℕ) : Bool :=
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 59, 97, 149, 173, 181, 1103] : List ℕ).all fun q => decide (q=1 ∨ q=p ∨ ¬q∣p)

  have prime_pass {p : ℕ} (h : p.Prime) : passes p=true := by
    apply List.all_eq_true.mpr; intro q _; apply decide_eq_true
    by_cases d : q∣p
    · exact ((Nat.dvd_prime h).mp d).elim Or.inl (fun e => Or.inr (Or.inl e))
    · exact Or.inr (Or.inr d)

  let checkTree (L U : ℚ) : ℕ → ℚ → ℕ → List ℕ → Bool :=
    Nat.rec (fun _ _ _ => false) (fun _ next g last ds =>
      (g<L) && (splits ds).all (fun z =>
        (List.range (Nat.log 2 (limit L g ds.length)+1)).all fun i =>
          let p := 2^i*z.1-1
          if last<p ∧ p<limit L g ds.length ∧ g*gain p<U ∧ passes p=true
          then next (g*gain p) p (p::z.2) else true))

  have gain1 (p : ℕ) : 1≤gain p := by unfold gain; exact le_add_of_nonneg_right (by positivity)

  have mass1 (R : Finset ℕ) : 1 ≤ mass R := Finset.one_le_prod (fun p _ => gain1 p)

  have safe (L U : ℚ) (n : ℕ) (g : ℚ) (last : ℕ) (ds : List ℕ)
      (yes : checkTree L U n g last ds=true) (g0 : 0<g) (ps : ∀p∈ds,Nat.Prime p)
      (R : Finset ℕ) (hr : ∀p∈R,p.Prime ∧ p≠2 ∧ ¬p∣ds.prod)
      (fl : ∀p∈R,last<p) (hb : cap R ds.prod) (low : L≤g*mass R) (up : g*mass R<U) : False := by
    induction n generalizing g last ds R with
    | zero => simp [checkTree] at yes
    | succ n ih =>
      change (_ && _)=true at yes
      obtain ⟨gg,rec⟩ := Bool.and_eq_true_iff.mp yes
      have gl : g<L := of_decide_eq_true gg
      have non : R.Nonempty := by
        by_contra! empty
        rw [empty] at low
        simp [mass] at low; linarith
      let p := R.min' non
      have mem : p∈R := R.min'_mem non
      have floor (t : ℕ) (h : t∈R) : p≤t := R.min'_le t h
      have prime := (hr p mem).1
      have dn : ds.prod≠0 := List.prod_ne_zero (by intro z; exact (ps 0 z).ne_zero rfl)
      have b := residual_bound dn hb hr floor
      rw [omega_list ds ps] at b
      have mpos : 0 < mass R := lt_of_lt_of_le zero_lt_one (mass1 R)
      have b' := mul_le_mul_of_nonneg_left b g0.le
      have gp : 0<g*mass R := mul_pos g0 mpos
      have lo' : (1-(4+2*(ds.length:ℚ))/(p+1))*L≤g := by
        by_cases sgn : 0≤1-(4+2*(ds.length:ℚ))/(p+1)
        · calc _ ≤ (1-(4+2*(ds.length:ℚ))/(p+1))*(g*mass R) := mul_le_mul_of_nonneg_left low sgn
               _ ≤ g := by linarith only [b']
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge sgn) (by linarith)).trans g0.le
      have xp : 0<(p:ℚ)+1 := by positivity
      have estimate : ((p:ℚ)+1)*(L-g)≤(4+2*(ds.length:ℚ))*L := by
        have q := mul_le_mul_of_nonneg_right lo' xp.le
        field_simp [xp.ne'] at q
        linarith
      have pc : p<limit L g ds.length := by
        apply (show p+1≤limit L g ds.length from ?_)
        apply Nat.le_floor
        push_cast; exact (le_div_iff₀ (by linarith)).mpr estimate
      have root (r : ℕ) (h : r∈R) : ¬r∣p+1 := by
        intro d
        have := OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.two_mul_le
          (hr r h).1 (hr r h).2.1 prime (hr p mem).2.1 d
        have := floor r h; have := prime.two_le; omega
      obtain ⟨_,dv,eq⟩ := Core19181Capacity.root_form hb (fun r h => ⟨(hr r h).1,(hr r h).2.1⟩) mem root
      change odd p∣ds.prod at dv
      obtain ⟨rs,hm,hs,hsub⟩ := splits_full ds ps dv
      let i := (p+1).factorization 2
      change p+1=2^i*odd p at eq
      have ordp : 0<odd p := Nat.ordCompl_pos 2 (by omega)
      have ix : i≤Nat.log 2 (limit L g ds.length) := Nat.le_log_of_pow_le (by decide)
        ((Nat.le_mul_of_pos_right _ ordp).trans (eq ▸ pc : 2^i*odd p≤_))
      have nequ : 2^i*odd p-1=p := by omega
      have massEq : gain p*mass (R.erase p)=mass R := mul_prod_erase R gain mem
      have g1 : 0<g*gain p := by have := gain1 p; positivity
      have small : g*gain p<U := calc
        _ ≤ (g*gain p)*mass (R.erase p) := le_mul_of_one_le_right g1.le (mass1 _)
        _ < U := by rwa [mul_assoc,massEq]
      have step := List.all_eq_true.mp (List.all_eq_true.mp rec _ hm) i (List.mem_range.mpr (by omega))
      change (if _ then _ else _) = true at step
      simp only [nequ,if_pos (show last<p ∧ p<limit L g ds.length ∧ g*gain p<U ∧ passes p=true from ⟨fl p mem,pc,small,prime_pass prime⟩)] at step
      apply ih (g*gain p) p (p::rs) step g1 (fun r h => (List.mem_cons.mp h).elim (fun v => v ▸ prime) (fun v => ps r (hsub r v))) (R.erase p)
      · intro r h
        have ht := hr r (mem_of_mem_erase h)
        refine ⟨ht.1,ht.2.1,?_⟩
        intro d
        rcases ht.1.dvd_mul.mp (show r∣p*rs.prod from d) with h1|h2
        · exact (ne_of_mem_erase h) ((Nat.prime_dvd_prime_iff_eq ht.1 prime).mp h1)
        · exact ht.2.2 (h2.trans (hs ▸ dvd_mul_left _ _))
      · intro r h; exact lt_of_le_of_ne (floor r (mem_of_mem_erase h)) (ne_of_mem_erase h).symm
      · have stepcap := Core19181Capacity.take_root hb mem hs
        change cap (R.erase p) (rs.prod*p) at stepcap
        simpa only [List.prod_cons,Nat.mul_comm p] using stepcap
      · rwa [mul_assoc,massEq]
      · rwa [mul_assoc,massEq]
  have nine_checked : checkTree ((9/8:ℚ)*2^24/(2^24+1)) (9/8) 14 1 3 [3,3] = true := by decide +kernel
  have eq := gain_ratio (by omega) (by decide) (fun p h => (hp p h).1.pos) bal
  norm_num at eq
  have t : (2:ℚ)^24≤2^a := pow_le_pow_right₀ (by norm_num) ha
  norm_num at t
  have u : mass T < 9/8 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤(2:ℚ)^a by positivity)]
  have l : (9/8:ℚ)*2^24/(2^24+1)≤ mass T := by
    norm_num
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0<(2:ℚ)^a+1 by positivity)]
  apply safe _ _ 14 1 3 [3,3] nine_checked (by norm_num) (by simp [Nat.prime_three]) T
  · simpa using hp
  · intro p hm
    have := (hp p hm).1.two_le; have := (hp p hm).2.1
    have ne : p≠3 := by rintro rfl; exact (hp 3 hm).2.2 (by decide)
    omega
  · simpa using initial_cap (show Odd ((3:ℕ)^2) by decide) (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) bal
  · simpa using l
  · simpa using u

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem first_prime {e k a : ℕ} {T : Finset ℕ} (he : 2≤e)
    (hl : 3^e < 2^k) (hu : 2^k < 2*3^e) (ka : k+2≤a)
    (hp : ∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣3^e)
    (bal : (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*3^e*∏p∈T,p) :
    ∃ p∈T, p ≤ (8+4*e)*3^e ∧ (∀r∈T,p≤r) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ j ≤ e ∧ p+1=2^i*3^j := by
  let odd (p : ℕ) := ordCompl[2] (p+1)

  let cap (S : Finset ℕ) (D : ℕ) := (∏p∈S,odd p) ∣ D*∏p∈S,p

  let gain (p : ℕ) : ℚ := 1+1/(p:ℚ)

  let mass (S : Finset ℕ) : ℚ := ∏p∈S,gain p

  let loss (p : ℕ) : ℚ := 2/((p:ℚ)+1)
  have residual_bound {R : Finset ℕ} {D x : ℕ} (hD : D≠0)
      (hcap : cap R D) (hr : ∀p∈R,p.Prime ∧ p≠2 ∧ ¬p∣D) (floor : ∀p∈R,x≤p) :
      (1-(4+2*(Ω D:ℚ))/(x+1))*mass R≤1 := remaining_mass hD hcap hr floor
  have initial_cap {S : Finset ℕ} {h u D : ℕ} (hD : Odd D) (hp : ∀p∈S,p.Prime ∧ p≠2)
      (bal : u*(∏p∈S,(1+p))=2^h*D*∏p∈S,p) : cap S D := shift_capacity hD hp bal
  have gain_ratio {a e k : ℕ} {T : Finset ℕ} (ka : k≤a) (hk : 1≤k) (hp : ∀p∈T,0<p)
      (bal : (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*3^e*∏p∈T,p) :
      ((2:ℚ)^a+1)*mass T * 2^(k-1)=2^a*3^e := exact_gain ka hk hp bal
  have gain1 (p : ℕ) : 1≤gain p := by unfold gain; exact le_add_of_nonneg_right (by positivity)

  have mass1 (R : Finset ℕ) : 1 ≤ mass R := Finset.one_le_prod (fun p _ => gain1 p)
  have dk : 1≤k := by
    by_contra! bad
    obtain rfl : k=0 := by omega
    have h : 1≤(3:ℕ)^e := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  let t : ℚ := 3^e
  let w : ℚ := 2^(k-1)
  let x : ℚ := 2^a
  have ne : 2^(k-1)*2=2^k := by rw [←pow_succ,show k-1+1=k by omega]
  have closeN : 2^(k-1)+1≤3^e := by omega
  have wpos : 0<w := by dsimp [w]; positivity
  have top : t≤2*w := by dsimp [t,w]; exact_mod_cast (show 3^e≤2*2^(k-1) by omega)
  have gap : w+1≤t := by dsimp [w,t]; exact_mod_cast closeN
  have nx : 4*2^k≤(2:ℕ)^a := by
    have v := Nat.pow_le_pow_right (by decide : 0<2) ka
    rw [pow_add] at v; omega
  have enough : 2*t≤x := by dsimp [x,t]; exact_mod_cast (show 2*3^e≤2^a by omega)
  have eq := gain_ratio (by omega) dk (fun p h => (hp p h).1.pos) bal
  change (x+1)*mass T*w=x*t at eq
  have ml : t+w≤2*w*mass T := by
    by_contra! bad
    have a1 : x≤x*(t-w) := by nlinarith [mul_nonneg (show 0≤x by dsimp [x]; positivity) (show 0≤t-w-1 by linarith)]
    nlinarith [mul_lt_mul_of_pos_left bad (show 0<x+1 by dsimp [x]; positivity)]
  have non : T.Nonempty := by
    by_contra! em; rw [em] at ml; simp [mass] at ml; linarith
  let p := T.min' non
  have hm : p∈T := T.min'_mem non
  have floor (r) (hr : r∈T) : p≤r := T.min'_le r hr
  have hcap := initial_cap (show Odd ((3:ℕ)^e) from (by decide : Odd (3:ℕ)).pow) (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) bal
  have rc := residual_bound (by positivity : 3^e≠0) hcap hp floor
  rw [ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_three] at rc
  have pp : (0:ℚ)<p+1 := by positivity
  have small : (p:ℚ)+1 ≤ (4+2*(e:ℚ))*(t+w) := by
    have m := mass1 T
    by_contra! big
    have l : 0<(p:ℚ)+1-(4+2*(e:ℚ)) := by
      have z : 1≤t+w := by linarith
      nlinarith [mul_nonneg (show 0≤4+2*(e:ℚ) by positivity) (sub_nonneg.mpr z)]
    have rc' : ((p:ℚ)+1-(4+2*(e:ℚ)))*mass T≤p+1 := by
      have v := (mul_le_mul_of_nonneg_right rc pp.le)
      field_simp [pp.ne'] at v; linarith
    have b1 := mul_le_mul_of_nonneg_left rc' (show 0≤2*w by linarith)
    have b2 := mul_le_mul_of_nonneg_left ml l.le
    have b3 := mul_le_mul_of_nonneg_left (show 1≤t-w by linarith) pp.le
    nlinarith
  have capsize : p≤(8+4*e)*3^e := by
    have cmp := mul_le_mul_of_nonneg_left (show t+w≤2*t by linarith) (show 0≤4+2*(e:ℚ) by positivity)
    have pq : (p:ℚ)≤(8+4*(e:ℚ))*3^e := by change (p:ℚ)≤(8+4*(e:ℚ))*t; nlinarith
    exact_mod_cast pq
  obtain ⟨hi,div,ee⟩ := Core19181Capacity.root_form hcap (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) hm
    (fun r h d => by
      have := OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.two_mul_le (hp r h).1 (hp r h).2.1 (hp p hm).1 (hp p hm).2.1 d
      have := floor r h; have := (hp p hm).1.two_le; omega)
  obtain ⟨j,hj,eqj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp div
  exact ⟨p,hm,capsize,floor,_,j,hi,hj,eqj ▸ ee⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem nine_classification :
  let Input (e k a : ℕ) : Prop :=
    let u := 2^a+1
    let P := fun x : ℕ => x.primeFactors.filter (fun q => q≠2 ∧ ¬q∣3^e)
    let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
    let T := step^[a] (P u)
    max 5 k ≤ a ∧ a % 24 ≠ 12 ∧ a % 2 = 0 ∧
      (a % 4 = 2 → 3 * 2 ^ k < 5 * 3 ^ e) ∧ (a % 12 = 6 → 48 * 2 ^ k < 65 * 3 ^ e) ∧
      (∀ b ∈ ({42, 72, 74, 78} : Finset ℕ), ¬ (b ∣ a ∧ Odd (a / b))) ∧
      1 ≤ (T.filter (fun z => z % 3 = 2)).card ∧ (T.filter (fun z => z % 3 = 2)).card ≤ e ∧
      u.Coprime (3 ^ e) ∧ Squarefree u ∧
      u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*3^e*(∏ z ∈ T, z)
  ∀{a k : ℕ}, 3^2<2^k → 2^k<2*3^2 → Input 2 k a → k=4 ∧ a=8 := by
  intro Input
  have data_of_input {a e k} (ha : Input e k a) :
      ∃T : Finset ℕ,(∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣3^e) ∧
      (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*3^e*∏p∈T,p := by
    exact ⟨_,iter_spec (filter_spec (3^e)) (2^a+1) a,ha.2.2.2.2.2.2.2.2.2.2⟩
  have nine_class {a k : ℕ} (lower : 3^2<2^k) (upper : 2^k<2*3^2) (inp : Input 2 k a) :
      k=4 ∧ a=8 := by
    have low : 4≤k := by by_contra! sm; have := Nat.pow_le_pow_right (by decide : 0<2) (show k≤3 by omega); omega
    have hi : k≤4 := by by_contra! sm; have := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤k by omega); omega
    obtain rfl : k=4 := by omega
    obtain ⟨T,hp,bal⟩ := data_of_input inp
    have h := nine_height (T:=T) (a:=a)
    have bound : a<24 := by by_contra! big; exact h big hp bal
    have h5 := inp.1; have h12 := inp.2.1; have he := inp.2.2.1; have h4 := inp.2.2.2.1
    have n4 : a%4≠2 := by intro hx; have := h4 hx; omega
    have cases : a=8 ∨ a=16 ∨ a=20 := by omega
    have no3 : ¬3∣∏p∈T,p := by
      intro v
      obtain ⟨p,hm,dv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p:ℕ=>p)).mp v
      obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p hm).1).mp dv
      exact (hp 3 hm).2.2 (by decide)
    have not27 : ¬27 ∣ (2^a+1)*(∏ p∈T,(1+p)) := by
      rw [bal]; intro hd
      have h' : 9*3 ∣ 9*(2^(a+1-4)*∏p∈T,p) := by convert hd using 1 <;> ring
      have v := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<9) h'
      exact (Nat.prime_three.dvd_mul.mp v).elim (fun bad => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow bad)) no3
    have mem {p : ℕ} (pp : p.Prime) (p2 : p≠2) (p3 : ¬p∣(3:ℕ)^2) := (flow' hp bal pp p2 p3).mpr
    refine ⟨rfl,?_⟩
    rcases cases with rfl|rfl|rfl
    · rfl
    all_goals exfalso
    · have h65 : 65537∈T := mem (by norm_num1) (by decide) (by decide) (.inl (by decide))
      have h11 : 11∈T := mem (by decide) (by decide) (by decide) (.inr ⟨65537,h65,by decide,by decide⟩)
      exact not27 (dvd_mul_of_dvd_right (((by decide : 27∣(1+65537)*(1+11))).trans (pair_dvd h65 h11 (by decide))) _)
    · have h17 : 17∈T := mem (by decide) (by decide) (by decide) (.inl (by decide))
      have ha : 61681∈T := mem (by norm_num1) (by decide) (by decide) (.inl (by decide))
      have hb : 30841∈T := mem (by norm_num1) (by decide) (by decide) (.inr ⟨61681,ha,by decide,by decide⟩)
      have hc : 2203∈T := mem (by norm_num1) (by decide) (by decide) (.inr ⟨30841,hb,by decide,by decide⟩)
      have h29 : 29∈T := mem (by decide) (by decide) (by decide) (.inr ⟨2203,hc,by decide,by decide⟩)
      exact not27 (dvd_mul_of_dvd_right (((by decide : 27∣(1+17)*(1+29))).trans (pair_dvd h17 h29 (by decide))) _)
  intro a k hl hu h
  exact nine_class hl hu h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem eight_realized :
  let Input (e k a : ℕ) : Prop :=
    let u := 2^a+1
    let P := fun x : ℕ => x.primeFactors.filter (fun q => q≠2 ∧ ¬q∣3^e)
    let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
    let T := step^[a] (P u)
    max 5 k ≤ a ∧ a % 24 ≠ 12 ∧ a % 2 = 0 ∧
      (a % 4 = 2 → 3 * 2 ^ k < 5 * 3 ^ e) ∧ (a % 12 = 6 → 48 * 2 ^ k < 65 * 3 ^ e) ∧
      (∀ b ∈ ({42, 72, 74, 78} : Finset ℕ), ¬ (b ∣ a ∧ Odd (a / b))) ∧
      1 ≤ (T.filter (fun z => z % 3 = 2)).card ∧ (T.filter (fun z => z % 3 = 2)).card ≤ e ∧
      u.Coprime (3 ^ e) ∧ Squarefree u ∧
      u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*3^e*(∏ z ∈ T, z)
  Input 2 4 8 := by
  intro Input
  let P := fun x : ℕ => x.primeFactors.filter (fun q => q≠2 ∧ ¬q∣3^2)
  let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
  let T : Finset ℕ := {11,43,257}
  have start : step^[2] (P (2^8+1))=T := by decide +kernel
  have stable : step T=T := by decide +kernel
  have fixed (n : ℕ) : step^[n] T=T := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,stable]
  have closure : step^[8] (P (2^8+1))=T := by
    rw [show 8=6+2 by decide,Function.iterate_add_apply,start,fixed]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 1≤((step^[8] (P (2^8+1))).filter _).card ∧ _
  rw [closure]; decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem cancel_gcd {a e k p : ℕ} {R : Finset ℕ} (abs : p∉R) :
    ((2^a+1)*(∏r∈insert p R,(1+r))=2^(a+1-k)*3^e*∏r∈insert p R,r) ↔
    (let d := (p+1).gcd (3^e)
     (2^a+1)*((p+1)/d)*(∏r∈R,(1+r))=2^(a+1-k)*(3^e/d)*p*(∏r∈R,r)) := by
  let d := (p+1).gcd (3^e)
  have pos : 0<d := Nat.gcd_pos_of_pos_left _ (by omega)
  have x : ((p+1)/d)*d=p+1 := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have y : (3^e/d)*d=3^e := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  rw [prod_insert abs,prod_insert abs,Nat.add_comm 1 p]
  change _ ↔ (2^a+1)*((p+1)/d)*(∏r∈R,(1+r))=2^(a+1-k)*(3^e/d)*p*(∏r∈R,r)
  conv_rhs => rw [←Nat.mul_left_inj pos.ne']
  calc _ ↔ (2^a+1)*(((p+1)/d)*d)*(∏r∈R,(1+r))=2^(a+1-k)*((3^e/d)*d)*p*(∏r∈R,r) := by rw [x,y]; constructor <;> intro h <;> convert h using 1 <;> ring
       _ ↔ _ := by constructor <;> intro h <;> convert h using 1 <;> ring

def H1 : Prop :=
  let admissible (e k a : ℕ) (T : Finset ℕ) : Prop :=
    max 5 k ≤ a ∧ a % 24 ≠ 12 ∧ a % 2 = 0 ∧
      (a % 4 = 2 → 3 * 2 ^ k < 5 * 3 ^ e) ∧ (a % 12 = 6 → 48 * 2 ^ k < 65 * 3 ^ e) ∧
      (∀ b ∈ ({42, 72, 74, 78} : Finset ℕ), ¬ (b ∣ a ∧ Odd (a / b))) ∧
      1 ≤ (T.filter (fun z => z % 3 = 2)).card ∧ (T.filter (fun z => z % 3 = 2)).card ≤ e ∧
      (2^a+1).Coprime (3 ^ e) ∧ Squarefree (2^a+1)

  let Fiber (e k p a : ℕ) : Prop :=
    let d := (p+1).gcd (3^e)
    k+2≤a ∧ ∃ R : Finset ℕ,(∀r∈R,p<r ∧ r.Prime ∧ r≠2 ∧ ¬r∣3^e) ∧
      admissible e k a (insert p R) ∧
      (2^a+1)*((p+1)/d)*(∏r∈R,(1+r))=2^(a+1-k)*(3^e/d)*p*(∏r∈R,r)
  ∀e k p : ℕ,3≤e → 3^e<2^k → 2^k<2*3^e →
    p≤(8+4*e)*3^e → (p.Prime ∧ p≠2 ∧ ¬p∣3^e) → (∃ i : ℕ, 1 ≤ i ∧ p+1=2^i) →
    {a : ℕ | Fiber e k p a}.Finite

def H2 : Prop :=
  let admissible (e k a : ℕ) (T : Finset ℕ) : Prop :=
    max 5 k ≤ a ∧ a % 24 ≠ 12 ∧ a % 2 = 0 ∧
      (a % 4 = 2 → 3 * 2 ^ k < 5 * 3 ^ e) ∧ (a % 12 = 6 → 48 * 2 ^ k < 65 * 3 ^ e) ∧
      (∀ b ∈ ({42, 72, 74, 78} : Finset ℕ), ¬ (b ∣ a ∧ Odd (a / b))) ∧
      1 ≤ (T.filter (fun z => z % 3 = 2)).card ∧ (T.filter (fun z => z % 3 = 2)).card ≤ e ∧
      (2^a+1).Coprime (3 ^ e) ∧ Squarefree (2^a+1)

  let Fiber (e k p a : ℕ) : Prop :=
    let d := (p+1).gcd (3^e)
    k+2≤a ∧ ∃ R : Finset ℕ,(∀r∈R,p<r ∧ r.Prime ∧ r≠2 ∧ ¬r∣3^e) ∧
      admissible e k a (insert p R) ∧
      (2^a+1)*((p+1)/d)*(∏r∈R,(1+r))=2^(a+1-k)*(3^e/d)*p*(∏r∈R,r)
  ∀e k p : ℕ,3≤e → 3^e<2^k → 2^k<2*3^e →
    p≤(8+4*e)*3^e → (p.Prime ∧ p≠2 ∧ ¬p∣3^e) →
    (∃ i j : ℕ, 1 ≤ i ∧ 1≤j ∧ j≤e ∧ p+1=2^i*3^j) → {a : ℕ | Fiber e k p a}.Finite

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R1.H1 := by
  intro pure mixed
  let Input (e k a : ℕ) : Prop :=
    let u := 2^a+1
    let P := fun x : ℕ => x.primeFactors.filter (fun q => q≠2 ∧ ¬q∣3^e)
    let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
    let T := step^[a] (P u)
    max 5 k ≤ a ∧ a % 24 ≠ 12 ∧ a % 2 = 0 ∧
      (a % 4 = 2 → 3 * 2 ^ k < 5 * 3 ^ e) ∧ (a % 12 = 6 → 48 * 2 ^ k < 65 * 3 ^ e) ∧
      (∀ b ∈ ({42, 72, 74, 78} : Finset ℕ), ¬ (b ∣ a ∧ Odd (a / b))) ∧
      1 ≤ (T.filter (fun z => z % 3 = 2)).card ∧ (T.filter (fun z => z % 3 = 2)).card ≤ e ∧
      u.Coprime (3 ^ e) ∧ Squarefree u ∧
      u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*3^e*(∏ z ∈ T, z)
  let admissible (e k a : ℕ) (T : Finset ℕ) : Prop :=
    max 5 k ≤ a ∧ a % 24 ≠ 12 ∧ a % 2 = 0 ∧
      (a % 4 = 2 → 3 * 2 ^ k < 5 * 3 ^ e) ∧ (a % 12 = 6 → 48 * 2 ^ k < 65 * 3 ^ e) ∧
      (∀ b ∈ ({42, 72, 74, 78} : Finset ℕ), ¬ (b ∣ a ∧ Odd (a / b))) ∧
      1 ≤ (T.filter (fun z => z % 3 = 2)).card ∧ (T.filter (fun z => z % 3 = 2)).card ≤ e ∧
      (2^a+1).Coprime (3 ^ e) ∧ Squarefree (2^a+1)

  let Fiber (e k p a : ℕ) : Prop :=
    let d := (p+1).gcd (3^e)
    k+2≤a ∧ ∃ R : Finset ℕ,(∀r∈R,p<r ∧ r.Prime ∧ r≠2 ∧ ¬r∣3^e) ∧
      admissible e k a (insert p R) ∧
      (2^a+1)*((p+1)/d)*(∏r∈R,(1+r))=2^(a+1-k)*(3^e/d)*p*(∏r∈R,r)
  have data_of_input {a e k} (ha : Input e k a) :
      ∃T : Finset ℕ,(∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣3^e) ∧
      (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*3^e*∏p∈T,p := by
    exact ⟨_,iter_spec (filter_spec (3^e)) (2^a+1) a,ha.2.2.2.2.2.2.2.2.2.2⟩
  have input_parts {e k a : ℕ} {T : Finset ℕ} (hp : ∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣3^e)
      (bal : (2^a+1)*(∏r∈T,(1+r))=2^(a+1-k)*3^e*∏r∈T,r) :
      Input e k a ↔ admissible e k a T := by
    have hT := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2.canonical hp bal
    unfold Input
    dsimp only at hT ⊢
    rw [hT]; unfold admissible; tauto

  have extract {a e k : ℕ} (he : 2≤e) (hl : 3^e<2^k) (hu : 2^k<2*3^e)
      (ka : k+2≤a) (inp : Input e k a) :
      ∃p≤(8+4*e)*3^e, (p.Prime ∧ p≠2 ∧ ¬p∣3^e) ∧
        ((∃i : ℕ, 1 ≤ i ∧ p+1=2^i) ∨ (∃i j : ℕ, 1 ≤ i ∧ 1≤j ∧ j≤e ∧ p+1=2^i*3^j)) ∧
        Fiber e k p a := by
    obtain ⟨T,hp,bal⟩ := data_of_input inp
    obtain ⟨p,hm,bound,fl,i,j,hi,hj,eq⟩ := first_prime he hl hu ka hp bal
    have adm := (input_parts hp bal).mp inp
    refine ⟨p,bound,hp p hm,?_,ka,T.erase p,?_,?_,?_⟩
    · by_cases hz : j=0
      · exact Or.inl ⟨i,hi,by simpa [hz] using eq⟩
      · exact Or.inr ⟨i,j,hi,by omega,hj,eq⟩
    · intro r h
      exact ⟨lt_of_le_of_ne (fl r (mem_of_mem_erase h)) (ne_of_mem_erase h).symm,hp r (mem_of_mem_erase h)⟩
    · rwa [insert_erase hm]
    · apply (cancel_gcd (notMem_erase _ _)).mp
      rwa [insert_erase hm]

  have restore {a e k p : ℕ} (ph : p.Prime ∧ p≠2 ∧ ¬p∣3^e) (f : Fiber e k p a) : Input e k a := by
    obtain ⟨_,R,hr,ad,eq⟩ := f
    have pr : p∉R := fun hm => (Nat.lt_irrefl p) (hr p hm).1
    have hp (q : ℕ) (hm : q∈insert p R) : q.Prime ∧ q≠2 ∧ ¬q∣3^e := by
      rcases mem_insert.mp hm with rfl|r
      · exact ph
      · exact (hr _ r).2
    exact (input_parts hp ((cancel_gcd pr).mpr eq)).mpr ad
  have nine_class {a k : ℕ} (l : 3^2<2^k) (h : 2^k<2*3^2) (x : Input 2 k a) : k=4 ∧ a=8 := nine_classification l h x
  let One : Prop := ∀e k p : ℕ,3≤e → 3^e<2^k → 2^k<2*3^e →
    p≤(8+4*e)*3^e → (p.Prime ∧ p≠2 ∧ ¬p∣3^e) → (∃ i : ℕ, 1 ≤ i ∧ p+1=2^i) →
    {a : ℕ | Fiber e k p a}.Finite

  let Mixed : Prop := ∀e k p : ℕ,3≤e → 3^e<2^k → 2^k<2*3^e →
    p≤(8+4*e)*3^e → (p.Prime ∧ p≠2 ∧ ¬p∣3^e) →
    (∃ i j : ℕ, 1 ≤ i ∧ 1≤j ∧ j≤e ∧ p+1=2^i*3^j) → {a : ℕ | Fiber e k p a}.Finite

  have assemble (one : One) (mixed : Mixed) :
      ∀ e k : ℕ,2≤e → 3^e<2^k → 2^k<2*3^e → {a : ℕ | Input e k a}.Finite := by
    classical
    intro e k he low high
    by_cases eq : e=2
    · subst e
      apply (Set.finite_singleton 8).subset
      intro a ha
      exact (nine_class low high ha).2
    have e3 : 3≤e := by omega
    let K := (range ((8+4*e)*3^e+1)).filter fun p =>
      (p.Prime ∧ p≠2 ∧ ¬p∣3^e) ∧
      ((∃i : ℕ, 1 ≤ i ∧ p+1=2^i) ∨ (∃i j : ℕ, 1 ≤ i ∧ 1≤j ∧ j≤e ∧ p+1=2^i*3^j))
    have per (p : ℕ) (hm : p∈K) : {a : ℕ | Fiber e k p a}.Finite := by
      obtain ⟨rp,ph,form⟩ := mem_filter.mp hm
      have b := mem_range.mp rp
      exact form.elim (one e k p e3 low high (by omega) ph) (mixed e k p e3 low high (by omega) ph)
    have all := K.finite_toSet.biUnion (fun p h => per p h)
    apply ((Set.finite_Iic (k+2)).union all).subset
    intro a ha
    by_cases b : k+2≤a
    · obtain ⟨p,bp,ph,form,f⟩ := extract he low high b ha
      have hm : p∈K := mem_filter.mpr ⟨mem_range.mpr (by omega),ph,form⟩
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨p,hm,f⟩)
    · exact Or.inl (by change a≤k+2; omega)
  exact assemble pure mixed

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem reverse_implication (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R1.H1) : H1 ∧ H2 := by
  let Input (e k a : ℕ) : Prop :=
    let u := 2^a+1
    let P := fun x : ℕ => x.primeFactors.filter (fun q => q≠2 ∧ ¬q∣3^e)
    let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
    let T := step^[a] (P u)
    max 5 k ≤ a ∧ a % 24 ≠ 12 ∧ a % 2 = 0 ∧
      (a % 4 = 2 → 3 * 2 ^ k < 5 * 3 ^ e) ∧ (a % 12 = 6 → 48 * 2 ^ k < 65 * 3 ^ e) ∧
      (∀ b ∈ ({42, 72, 74, 78} : Finset ℕ), ¬ (b ∣ a ∧ Odd (a / b))) ∧
      1 ≤ (T.filter (fun z => z % 3 = 2)).card ∧ (T.filter (fun z => z % 3 = 2)).card ≤ e ∧
      u.Coprime (3 ^ e) ∧ Squarefree u ∧
      u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*3^e*(∏ z ∈ T, z)
  let admissible (e k a : ℕ) (T : Finset ℕ) : Prop :=
    max 5 k ≤ a ∧ a % 24 ≠ 12 ∧ a % 2 = 0 ∧
      (a % 4 = 2 → 3 * 2 ^ k < 5 * 3 ^ e) ∧ (a % 12 = 6 → 48 * 2 ^ k < 65 * 3 ^ e) ∧
      (∀ b ∈ ({42, 72, 74, 78} : Finset ℕ), ¬ (b ∣ a ∧ Odd (a / b))) ∧
      1 ≤ (T.filter (fun z => z % 3 = 2)).card ∧ (T.filter (fun z => z % 3 = 2)).card ≤ e ∧
      (2^a+1).Coprime (3 ^ e) ∧ Squarefree (2^a+1)

  let Fiber (e k p a : ℕ) : Prop :=
    let d := (p+1).gcd (3^e)
    k+2≤a ∧ ∃ R : Finset ℕ,(∀r∈R,p<r ∧ r.Prime ∧ r≠2 ∧ ¬r∣3^e) ∧
      admissible e k a (insert p R) ∧
      (2^a+1)*((p+1)/d)*(∏r∈R,(1+r))=2^(a+1-k)*(3^e/d)*p*(∏r∈R,r)
  have input_parts {e k a : ℕ} {T : Finset ℕ} (hp : ∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣3^e)
      (bal : (2^a+1)*(∏r∈T,(1+r))=2^(a+1-k)*3^e*∏r∈T,r) :
      Input e k a ↔ admissible e k a T := by
    have hT := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2.canonical hp bal
    unfold Input
    dsimp only at hT ⊢
    rw [hT]; unfold admissible; tauto

  have restore {a e k p : ℕ} (ph : p.Prime ∧ p≠2 ∧ ¬p∣3^e) (f : Fiber e k p a) : Input e k a := by
    obtain ⟨_,R,hr,ad,eq⟩ := f
    have pr : p∉R := fun hm => (Nat.lt_irrefl p) (hr p hm).1
    have hp (q : ℕ) (hm : q∈insert p R) : q.Prime ∧ q≠2 ∧ ¬q∣3^e := by
      rcases mem_insert.mp hm with rfl|r
      · exact ph
      · exact (hr _ r).2
    exact (input_parts hp ((cancel_gcd pr).mpr eq)).mpr ad
  let One : Prop := ∀e k p : ℕ,3≤e → 3^e<2^k → 2^k<2*3^e →
    p≤(8+4*e)*3^e → (p.Prime ∧ p≠2 ∧ ¬p∣3^e) → (∃ i : ℕ, 1 ≤ i ∧ p+1=2^i) →
    {a : ℕ | Fiber e k p a}.Finite

  let Mixed : Prop := ∀e k p : ℕ,3≤e → 3^e<2^k → 2^k<2*3^e →
    p≤(8+4*e)*3^e → (p.Prime ∧ p≠2 ∧ ¬p∣3^e) →
    (∃ i j : ℕ, 1 ≤ i ∧ 1≤j ∧ j≤e ∧ p+1=2^i*3^j) → {a : ℕ | Fiber e k p a}.Finite

  have converse (orig : ∀ e k : ℕ,2≤e → 3^e<2^k → 2^k<2*3^e → {a : ℕ | Input e k a}.Finite) :
      One ∧ Mixed := by
    constructor <;> intro e k p he hl hu bound ph form <;>
      exact (orig e k (by omega) hl hu).subset (fun _ h => restore ph h)
  exact converse h

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R1_H1_R1
