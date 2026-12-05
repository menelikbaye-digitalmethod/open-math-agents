import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R3
import Mathlib

/-! A primorial cutoff for second-layer suppliers and a mod-24 obstruction on the repeated core. -/

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R3.H3.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R3.H3
-- Credit: @RubberDuckDebug316
-- The prime 3 observation of @goncalomsdias in #348967 motivates the core obstruction.
-- The unitary prime valuation bookkeeping goes back to Wall, and appears in #915 and #63076.

namespace OMA.OddSeedPair

theorem odd_positive {c : ℕ} (h : Odd c) : 0<c := by obtain ⟨k,hk⟩ := h; omega

theorem seed_mod_eight {a q : ℕ} (ho : a%2=1) (hq : q.Prime) (hd : q∣2^a+1) :
    q%8=1 ∨ q%8=3 := by
  have he : a=2*(a/2)+1 := by omega
  have a0 : a≠0 := by omega
  have q2 : q≠2 := by
    rintro rfl
    have ev : 2∣2^a := dvd_pow_self _ a0
    have bad : 2∣1 := (Nat.dvd_add_right ev).mp hd
    omega
  let : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_neg_two_iff q2).mp
  have z : ((2:ZMod q)^a+1)=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  refine ⟨(2:ZMod q)^(a/2+1),?_⟩
  have eq : ((2:ZMod q)^(a/2+1))*2^(a/2+1)=2*(2:ZMod q)^a := by
    rw [←pow_add]
    calc _ = (2:ZMod q)^(a+1) := by congr 1; omega
         _ = _ := by rw [pow_succ]; ring
  rw [eq]
  linear_combination -2*z

private theorem prime_product_value {S : Finset ℕ} (ps : ∀ p∈S,p.Prime) (q : ℕ) :
    (∏ p∈S,p).factorization q=if q∈S then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p h => (ps p h).ne_zero)]
  calc ∑ p∈S,p.factorization q = ∑ p∈S,(if p=q then 1 else 0) := by
         apply Finset.sum_congr rfl
         intro p hp
         rw [(ps p hp).factorization,Finsupp.single_apply]
       _ = _ := by simp

theorem seed_component {a c : ℕ} (ha : 0<a) (hc : Odd c) :
    2^a+1∣∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p) := by
  have c0 := (odd_positive hc).ne'
  have evenpart := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c
  have two : 2∈(2^a*c).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,evenpart,by positivity⟩
  have val : (2^a*c).factorization 2=a := by
    rw [Nat.factorization_mul (by positivity) c0,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
      (show ¬2∣c by obtain ⟨w,hw⟩ := hc; omega)]
    simp [Nat.factorization_pow,Nat.prime_two.factorization]
  have d := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^(2^a*c).factorization p) two
  simpa only [val,Nat.add_comm _ 1] using d

theorem odd_value {a c : ℕ} {S : Finset ℕ} (hc : c≠0) (ps : ∀ p∈S,p.Prime) {q : ℕ} (q2 : q≠2) :
    ((2*(2^a*c))*(∏ p∈S,p)).factorization q=c.factorization q+(if q∈S then 1 else 0) := by
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun p h => (ps p h).ne_zero)),
    Finsupp.add_apply,Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc,Finsupp.add_apply,prime_product_value ps]
  simp [Nat.factorization_pow,Nat.prime_two.factorization,Ne.symm q2]

theorem successor_cutoff {a c K p : ℕ} {S : Finset ℕ} (hc : c≠0) (oddA : a%2=1)
    (ps : ∀ t∈S,t.Prime) (pp : p.Prime) (seed : p∣2^a+1)
    (sd : p+1∣(2*(2^a*c))*(∏ t∈S,t)) (small : ∀ t∈S,t∣p+1 → t≤K) :
    p+1∣4*c*primorial K := by
  have nz : (2*(2^a*c))*(∏ t∈S,t)≠0 := Nat.mul_ne_zero (by positivity)
    (Finset.prod_ne_zero_iff.mpr (fun t ht => (ps t ht).ne_zero))
  have kpos := primorial_pos K
  apply (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero p) (by positivity)).mp
  intro t
  rw [Nat.factorization_mul (by positivity) kpos.ne',Finsupp.add_apply,
      Nat.factorization_mul (by decide) hc,Finsupp.add_apply]
  by_cases t2 : t=2
  · subst t
    have bound : (p+1).factorization 2<3 := by
      by_contra! h
      have d := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr h
      rcases seed_mod_eight oddA pp seed with m|m <;> change 8∣p+1 at d <;> omega
    have four : 2≤(4:ℕ).factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization
      (by decide : (4:ℕ)≠0)).mp (by decide : 2^2∣4)
    change (p+1).factorization 2≤(4:ℕ).factorization 2+c.factorization 2+(primorial K).factorization 2
    omega
  · have upper := (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero p) nz).mpr sd t
    rw [odd_value hc ps t2] at upper
    by_cases h : t∈S
    · rw [if_pos h] at upper
      by_cases dv : t∣p+1
      · have primeval := (ps t h).factorization_pos_of_dvd kpos.ne' ((ps t h).dvd_primorial_iff.mpr (small t h dv))
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd dv]
        exact Nat.zero_le _
    · rw [if_neg h] at upper
      omega

end OMA.OddSeedPair

namespace OMA.OddSeedPair

theorem second_layer {a c p r K : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0<a) (oddA : a%2=1)
    (hs : ∀ t∈S,t.Prime ∧ ¬t∣2^a*c)
    (balance : (∏ t∈(2^a*c).primeFactors,(1+t^(2^a*c).factorization t))*(∏ t∈S,(1+t))=
      (2*(2^a*c))*(∏ t∈S,t))
    (pm : p∈S) (rm : r∈S) (diff : p≠r) (pair : p*r∣2^a+1)
    (large : 4*c*primorial K < min p r) :
    ∃ t∈S,∃ v∈S,K<t ∧ K<v ∧ t≠v ∧ t∣p+1 ∧ v∣r+1 ∧ ¬t∣2^a+1 ∧ ¬v∣2^a+1 := by
  let U := ∏ t∈(2^a*c).primeFactors,(1+t^(2^a*c).factorization t)
  let V := ∏ t∈S,(1+t)
  let Y := (2*(2^a*c))*(∏ t∈S,t)
  change U*V=Y at balance
  have ps := fun t ht => (hs t ht).1
  have cpos := odd_positive hc
  have Y0 : Y≠0 := Nat.mul_ne_zero (by dsimp; positivity)
    (Finset.prod_ne_zero_iff.mpr (fun t h => (ps t h).ne_zero))
  have se : 2^a+1∣U := seed_component ha hc
  have sh {q : ℕ} (qm : q∈S) : q+1∣V := by
    simpa only [Nat.add_comm q 1] using Finset.dvd_prod_of_mem (fun t : ℕ => 1+t) qm
  have simple {t : ℕ} (tm : t∈S) : ¬t^2∣Y := by
    have nt := (hs t tm).2
    have t2 : t≠2 := fun e => nt (e ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    have nc : ¬t∣c := fun h => nt (dvd_mul_of_dvd_right h _)
    have val := odd_value (a:=a) (odd_positive hc).ne' ps t2
    rw [if_pos tm,Nat.factorization_eq_zero_of_not_dvd nc] at val
    intro sq
    have low := ((ps t tm).pow_dvd_iff_le_factorization Y0).mp sq
    change _≤((2*(2^a*c))*(∏ t∈S,t)).factorization t at low
    omega
  have down {q : ℕ} (qm : q∈S) (root : q∣2^a+1) (big : 4*c*primorial K<q) :
      ∃ t∈S,K<t ∧ t∣q+1 ∧ ¬t∣2^a+1 := by
    have s : q+1∣Y := by rw [←balance]; exact dvd_mul_of_dvd_right (sh qm) U
    have ex : ∃ t∈S,K<t ∧ t∣q+1 := by
      by_contra! no
      have bound := successor_cutoff (odd_positive hc).ne' oddA ps (ps q qm) root s (fun t tm dv => by
        by_contra! above; exact no t tm above dv)
      have pos := Nat.mul_pos (Nat.mul_pos (by decide : 0<4) (odd_positive hc)) (primorial_pos K)
      have lim := Nat.le_of_dvd pos bound
      omega
    obtain ⟨t,tm,sz,dv⟩ := ex
    refine ⟨t,tm,sz,dv,?_⟩
    intro hit
    apply simple tm
    rw [←balance,pow_two]
    exact Nat.mul_dvd_mul (hit.trans se) (dv.trans (sh qm))
  obtain ⟨t,tm,ts,te,tr⟩ := down pm ((dvd_mul_right p r).trans pair) (lt_min_iff.mp large).1
  obtain ⟨v,vm,vs,ve,vr⟩ := down rm ((dvd_mul_left r p).trans pair) (lt_min_iff.mp large).2
  refine ⟨t,tm,v,vm,ts,vs,?_,te,ve,tr,vr⟩
  rintro rfl
  have sub : ({p,r}:Finset ℕ)⊆S := Finset.insert_subset pm (Finset.singleton_subset_iff.mpr rm)
  have multi := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => 1+q) sub
  have both : (p+1)*(r+1)∣V := by simpa [V,Finset.prod_insert, diff, Nat.add_comm 1] using multi
  apply simple tm
  rw [←balance,pow_two]
  exact dvd_mul_of_dvd_right ((Nat.mul_dvd_mul te ve).trans both) U

end OMA.OddSeedPair

namespace OMA.OddSeedPair

theorem one_mod_of_prime_dvd {k n : ℕ} (hk : 1<k) (nz : n≠0)
    (all : ∀ p,p.Prime → p∣n → p%k=1) : n%k=1 := by
  revert nz all
  refine Nat.recOnMul (motive := fun n => n≠0 → (∀ p,p.Prime → p∣n → p%k=1) → n%k=1)
    (by simp) (by simp [Nat.mod_eq_of_lt hk]) (fun p pp _ h => h p pp (dvd_refl _)) ?_ n
  intro x y hx hy ne h
  have xx := hx (left_ne_zero_of_mul ne) (fun p pp dp => h p pp (dvd_mul_of_dvd_left dp y))
  have yy := hy (right_ne_zero_of_mul ne) (fun p pp dp => h p pp (dvd_mul_of_dvd_right dp x))
  rw [Nat.mul_mod,xx,yy,one_mul,Nat.mod_eq_of_lt hk]

theorem three_free_core {a c : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 3≤a) (ho : a%2=1)
    (hs : ∀ t∈S,t.Prime ∧ ¬t∣2^a*c)
    (balance : (∏ t∈(2^a*c).primeFactors,(1+t^(2^a*c).factorization t))*(∏ t∈S,(1+t))=
      (2*(2^a*c))*(∏ t∈S,t)) (nc : ¬3∣c) :
    ∃ q,q.Prime ∧ q∣2^a+1 ∧ q≠3 ∧ q%8=3 ∧
      (q∣c ∨ (q∈S ∧ q%24=19 ∧ ∃ s,s.Prime ∧ s∣c ∧ s%3=2 ∧ s∣q+1)) := by
  let U := ∏ t∈(2^a*c).primeFactors,(1+t^(2^a*c).factorization t)
  let V := ∏ t∈S,(1+t)
  let Y := (2*(2^a*c))*(∏ t∈S,t)
  change U*V=Y at balance
  have ps := fun t ht => (hs t ht).1
  have c0 := (odd_positive hc).ne'
  have Y0 : Y≠0 := Nat.mul_ne_zero (by dsimp; positivity)
    (Finset.prod_ne_zero_iff.mpr (fun t h => (ps t h).ne_zero))
  have su : 2^a+1∣U := seed_component (by omega) hc
  have root : 2^a+1∣Y := by rw [←balance]; exact dvd_mul_of_dvd_left su V
  have emit {q : ℕ} (qm : q∈S) : q+1∣V := by
    simpa only [Nat.add_comm q 1] using Finset.dvd_prod_of_mem (fun t : ℕ => 1+t) qm
  have absorb {p : ℕ} (pp : p.Prime) (p2 : p≠2) (dv : p∣Y) : p∣c ∨ p∈S := by
    by_contra! no
    have pos := pp.factorization_pos_of_dvd Y0 dv
    have val := odd_value (a:=a) c0 ps p2
    rw [Nat.factorization_eq_zero_of_not_dvd no.1,if_neg no.2] at val
    change 0<((2*(2^a*c))*(∏ t∈S,t)).factorization p at pos
    omega
  have div3 : 3∣2^a+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [(by decide : (2:ZMod 3)=-1),(Nat.odd_iff.mpr ho).neg_one_pow]
    norm_num
  have no9 : ¬9∣Y := by
    intro dv
    have val := odd_value (a:=a) c0 ps (by decide : (3:ℕ)≠2)
    rw [Nat.factorization_eq_zero_of_not_dvd nc] at val
    have low := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization Y0).mp (show 3^2∣Y from dv)
    change _≤((2*(2^a*c))*(∏ t∈S,t)).factorization 3 at low
    split at val <;> omega
  have simple_class {t : ℕ} (tm : t∈S) (t3 : t≠3) : t%3=1 := by
    have nd : ¬3∣t := fun dv => t3 ((Nat.prime_dvd_prime_iff_eq (by decide) (ps t tm)).mp dv).symm
    have no : ¬3∣t+1 := by
      intro dv
      apply no9
      rw [←balance]
      exact Nat.mul_dvd_mul (div3.trans su) (dv.trans (emit tm))
    omega
  obtain ⟨M,eqm⟩ := div3
  have dyad : 8∣2^a := (pow_dvd_pow 2 ha : 2^3∣2^a)
  have mm : M%8=3 := by omega
  have m3 : ¬3∣M := by
    intro dv
    apply no9
    apply Dvd.dvd.trans _ root
    rw [eqm]
    exact Nat.mul_dvd_mul (dvd_refl 3) dv
  have ex : ∃ q,q.Prime ∧ q∣M ∧ q%8≠1 := by
    by_contra! deny
    have eq := one_mod_of_prime_dvd (by decide : 1<8) (by omega : M≠0) deny
    omega
  obtain ⟨q,qp,qm,q8'⟩ := ex
  have qs : q∣2^a+1 := by rw [eqm]; exact dvd_mul_of_dvd_right qm _
  have q8 := (seed_mod_eight ho qp qs).resolve_left q8'
  have q3 : q≠3 := fun eq => m3 (eq ▸ qm)
  refine ⟨q,qp,qs,q3,q8,?_⟩
  rcases absorb qp (by omega) (qs.trans root) with d|inS
  · exact Or.inl d
  have qmod := simple_class inS q3
  refine Or.inr ⟨inS,by omega,?_⟩
  let w := (q+1)/4
  have eqw : q+1=4*w := by dsimp [w]; omega
  have oddw : w%2=1 := by omega
  have remw : w%3=2 := by omega
  have factor : ∃ s,s.Prime ∧ s∣w ∧ s%3≠1 := by
    by_contra! deny
    have eq := one_mod_of_prime_dvd (by decide : 1<3) (by omega : w≠0) deny
    omega
  obtain ⟨s,sp,sw,notone⟩ := factor
  have s2 : s≠2 := by rintro rfl; omega
  have s3 : ¬3∣s := fun d => (by omega : ¬3∣w) (d.trans sw)
  have sq : s∣q+1 := by rw [eqw]; exact dvd_mul_of_dvd_right sw 4
  have qY : q+1∣Y := by rw [←balance]; exact dvd_mul_of_dvd_right (emit inS) U
  have sc := (absorb sp s2 (sq.trans qY)).resolve_right (fun h => notone (simple_class h (by omega)))
  exact ⟨s,sp,sc,by omega,sq⟩

end OMA.OddSeedPair

namespace OMA.OddSeedPair

theorem impossible_core_residues {a c : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 3≤a) (ho : a%2=1)
    (hs : ∀ t∈S,t.Prime ∧ ¬t∣2^a*c)
    (balance : (∏ t∈(2^a*c).primeFactors,(1+t^(2^a*c).factorization t))*(∏ t∈S,(1+t))=
      (2*(2^a*c))*(∏ t∈S,t))
    (residues : ∀ t,t.Prime → t∣c → t%24=1 ∨ t%24=7 ∨ t%24=13) : False := by
  have nc : ¬3∣c := by
    intro d
    have bad := residues 3 Nat.prime_three d
    omega
  obtain ⟨q,qp,_,_,q8,inner|⟨_,_,s,sp,sc,smod,_⟩⟩ := three_free_core hc ha ho hs balance nc
  · rcases residues q qp inner with h|h|h <;> omega
  · rcases residues s sp sc with h|h|h <;> omega

end OMA.OddSeedPair

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R3_H3_R1

open OMA.OddSeedPair

/-- When 3 belongs to the repeated core, bound a pair of distinct nonseed successors. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    3∣c → ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 → S.card ≤ a + 1 →
      (∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y) →
      a % 2 = 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      ∀ t v : ℕ, t∈S → v∈S → t≠v → t∣p+1 → v∣r+1 →
      ¬t∣2^a+1 → ¬v∣2^a+1 → min t v ≤ K

/-- A repeated seed prime in the class 3 modulo 8 accounts for the second such factor. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬3∣c → ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 → S.card ≤ a + 1 →
      (∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y) →
      a % 2 = 1 →
      (∃ q,q.Prime ∧ q∣2^a+1 ∧ q≠3 ∧ q%8=3 ∧ q∣c) →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      ∀ t v : ℕ, t∈S → v∈S → t≠v → t∣p+1 → v∣r+1 →
      ¬t∣2^a+1 → ¬v∣2^a+1 → min t v ≤ K

/-- A simple seed prime in the class 19 modulo 24 feeds a repeated prime in the class 2 modulo 3. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬3∣c → ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 → S.card ≤ a + 1 →
      (∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y) →
      a % 2 = 1 →
      (∃ q,q.Prime ∧ q∣2^a+1 ∧ q∈S ∧ q%24=19 ∧
        ∃ s,s.Prime ∧ s∣c ∧ s%3=2 ∧ s∣q+1) →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      ∀ t v : ℕ, t∈S → v∈S → t≠v → t∣p+1 → v∣r+1 →
      ¬t∣2^a+1 → ¬v∣2^a+1 → min t v ≤ K

private theorem lift_pair {a c p r K : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0<a) (ho : a%2=1)
    (hs : ∀ t∈S,t.Prime ∧ ¬t∣2^a*c)
    (bal : (∏ t∈(2^a*c).primeFactors,(1+t^(2^a*c).factorization t))*(∏ t∈S,(1+t))=
      (2*(2^a*c))*(∏ t∈S,t))
    (pm : p∈S) (rm : r∈S) (ne : p≠r) (pair : p*r∣2^a+1)
    (ctl : ∀ t v : ℕ,t∈S → v∈S → t≠v → t∣p+1 → v∣r+1 → ¬t∣2^a+1 → ¬v∣2^a+1 → min t v≤K) :
    min p r≤4*c*primorial K := by
  by_contra! big
  obtain ⟨t,tm,v,vm,ts,vs,diff,te,ve,tv,vv⟩ := second_layer hc ha ho hs bal pm rm ne pair big
  exact (not_lt_of_ge (ctl t v tm vm diff te ve tv vv)) (lt_min ts vs)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R3.H3 := by
  intro inthree repeatseed repeatout c hc powerful
  by_cases three : 3∣c
  · obtain ⟨K,ctl⟩ := inthree c hc powerful three
    refine ⟨4*c*primorial K,?_⟩
    intro a S b u ha size sub hs bal ledger card entry ho p r pp rp pair pm rm diff
    exact lift_pair hc (by omega) ho hs bal pm rm diff pair (ctl a S ha size sub hs bal ledger card entry ho p r pp rp pair pm rm diff)
  · obtain ⟨K₁,first⟩ := repeatseed c hc powerful three
    obtain ⟨K₂,second⟩ := repeatout c hc powerful three
    refine ⟨4*c*primorial (max K₁ K₂),?_⟩
    intro a S b u ha size sub hs bal ledger card entry ho p r pp rp pair pm rm diff
    apply lift_pair hc (by omega) ho hs bal pm rm diff pair
    intro t v tm vm ne et ev nt nv
    obtain ⟨q,qp,qs,q3,q8,d|⟨qm,q24,after⟩⟩ := three_free_core hc (by omega) ho hs bal three
    · exact (first a S ha size sub hs bal ledger card entry ho ⟨q,qp,qs,q3,q8,d⟩ p r pp rp pair pm rm diff
        t v tm vm ne et ev nt nv).trans (le_max_left ..)
    · exact (second a S ha size sub hs bal ledger card entry ho ⟨q,qp,qs,qm,q24,after⟩ p r pp rp pair pm rm diff
        t v tm vm ne et ev nt nv).trans (le_max_right ..)

theorem restrictions (parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R3.H3) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩
  · intro c hc powerful _
    obtain ⟨B,bound⟩ := parent c hc powerful
    refine ⟨B+1,?_⟩
    intro a S b u ha size sub hs bal ledger card entry ho p r pp rp pair pm rm diff t v _ _ _ et ev _ _
    have cap := bound a S ha size sub hs bal ledger card entry ho p r pp rp pair pm rm diff
    have left := Nat.le_of_dvd (Nat.succ_pos p) et
    have right := Nat.le_of_dvd (Nat.succ_pos r) ev
    omega
  · intro c hc powerful _
    obtain ⟨B,bound⟩ := parent c hc powerful
    refine ⟨B+1,?_⟩
    intro a S b u ha size sub hs bal ledger card entry ho _ p r pp rp pair pm rm diff t v _ _ _ et ev _ _
    have cap := bound a S ha size sub hs bal ledger card entry ho p r pp rp pair pm rm diff
    have left := Nat.le_of_dvd (Nat.succ_pos p) et
    have right := Nat.le_of_dvd (Nat.succ_pos r) ev
    omega
  · intro c hc powerful _
    obtain ⟨B,bound⟩ := parent c hc powerful
    refine ⟨B+1,?_⟩
    intro a S b u ha size sub hs bal ledger card entry ho _ p r pp rp pair pm rm diff t v _ _ _ et ev _ _
    have cap := bound a S ha size sub hs bal ledger card entry ho p r pp rp pair pm rm diff
    have left := Nat.le_of_dvd (Nat.succ_pos p) et
    have right := Nat.le_of_dvd (Nat.succ_pos r) ev
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R3_H3_R1
