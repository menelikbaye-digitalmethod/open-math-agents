import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

/-! A reflected smooth-factor and abundance certificate for the 65537 branch.
The component balance and interval comparison lemmas come from the merged
Erdős 1052 ancestor. Each trial divisor is checked by integer arithmetic. -/
namespace UnitaryHighPartner
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open Window1052


private def products (limit : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | q::qs => products limit qs ++ (if 0<q ∧ q≤limit then (products (limit/q) qs).map (q * ·) else [])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem products_mem {L : List ℕ} {T : Finset ℕ} {limit : ℕ}
    (allowed : ∀x∈T,x∈L) (pos : ∀x∈T,0<x) (cap : ∏ x ∈ T, x ≤ limit) :
    (∏x ∈ T,x) ∈ products limit L := by
  induction L generalizing T limit with
  | nil =>
    have h : T=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => List.not_mem_nil (allowed x hx))
    simp [h,products]
  | cons q qs ih =>
    rw [products,List.mem_append]
    by_cases hq : q∈T
    · right
      have allow : ∀x∈T.erase q,x∈qs := fun x hx =>
        (List.mem_cons.mp (allowed x (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)
      have eq := Finset.mul_prod_erase T (fun x : ℕ => x) hq
      have pp := Finset.prod_pos (s:=T.erase q) (fun x hx => pos x (Finset.mem_of_mem_erase hx))
      have large : q≤limit := by
        apply le_trans _ cap
        rw [←eq]
        simpa using Nat.mul_le_mul_left q pp
      rw [if_pos ⟨pos q hq,large⟩]
      apply List.mem_map.mpr
      refine ⟨_,ih allow (fun x hx => pos x (Finset.mem_of_mem_erase hx)) ?_,eq⟩
      apply (Nat.le_div_iff_mul_le (pos q hq)).mpr
      rwa [Nat.mul_comm, eq]
    · left
      exact ih (fun x hx => (List.mem_cons.mp (allowed x hx)).resolve_left (fun e => hq (e ▸ hx))) pos cap

private def checkWindow (B : ℕ) (cands divs : List ℕ) : Bool :=
  (products (B+1) ([223,7933,19423]++cands)).all fun u =>
    (List.range 41).all fun k => (List.range 3).all fun j =>
      let p := 2^k*65537^j*u-1
      if k=0 ∨ p≤40422 ∨ B<p ∨ p%3≠1 then true
      else cands.contains p || divs.any (fun d => decide (1<d ∧ d<p ∧ p%d=0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem tableSound {B : ℕ} {cands divs : List ℕ} (ok : checkWindow B cands divs = true)
    (u : ℕ) (hu : u∈products (B+1) ([223,7933,19423]++cands)) (k : ℕ) (hk : k∈List.range 41)
    (j : ℕ) (hj : j∈List.range 3) :
    let p := 2^k*65537^j*u-1
    0<k → 40422<p → p≤B → p%3=1 → p∈cands ∨ ∃d∈divs,1<d ∧ d<p ∧ d∣p := by
  dsimp only
  intro kp l h r
  have val := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok u hu) k hk) j hj
  dsimp only at val
  rw [if_neg (by omega)] at val
  rcases Bool.or_eq_true_iff.mp val with mem|some
  · exact Or.inl (List.contains_iff_mem.mp mem)
  · obtain ⟨d,hd,pr⟩ := List.any_eq_true.mp some
    have w := of_decide_eq_true pr
    exact Or.inr ⟨d,hd,w.1,w.2.1,Nat.dvd_of_mod_eq_zero w.2.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checkedWindow {B p : ℕ} (cands divs : List ℕ) (capB : B≤1000000000000)
    (check : checkWindow B cands divs = true) (hp : p.Prime) (lo : 40422<p)
    (cap : p≤B) (residue : p%3=1)
    (available : ∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423]++65537::cands)
    (sq : ∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) : p∈cands := by
  let slots : List ℕ := [223,7933,19423]
  let bases := slots ++ cands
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
  have bound : ∏r∈t.primeFactors,r ≤ (B+1) := by
    rw [eq]
    have le := Nat.le_of_dvd ha0 (dt.trans dm)
    clear * - le ha cap
    omega
  have mem := products_mem (L:=bases) allow (fun r hr=>(Nat.mem_primeFactors.mp hr).1.pos) bound
  rw [eq] at mem
  have hk : k+1<41 := by
    by_contra! h
    have hlarge : (2:ℕ)^40≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have le := Nat.le_of_dvd ha0 (show 2^k∣a from ⟨m,em.symm⟩)
    norm_num at hlarge
    clear * - hlarge le ha cap capB
    omega
  have hj : j<3 := by
    by_contra! h
    have hlarge : (65537:ℕ)^3≤65537^j := Nat.pow_le_pow_right (by decide) h
    have le := Nat.le_of_dvd ha0 ((show 65537^j∣m from ⟨t,et.symm⟩).trans dm)
    norm_num at hlarge
    clear * - hlarge le ha cap capB
    omega
  have form : 2^(k+1)*65537^j*t-1=p := by rw [mul_assoc,et,pow_succ',mul_assoc,em,ha]; omega
  have row := tableSound check t mem (k+1) (List.mem_range.mpr hk) j (List.mem_range.mpr hj)
  dsimp only at row
  rw [form] at row
  rcases row (by omega) lo cap residue with hc|⟨d,_,hd1,hdp,hd⟩
  · exact hc
  · rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

private def core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
private def feasible (y floorNat : ℕ) (opts : List ℕ) : Prop :=
  ∃ X : Finset ℕ, X⊆opts.toFinset ∧
    (∏p∈X,(1+1/(p:ℚ)))≤34360432957/34359738368 ∧
    (floorNat:ℚ)/10000000000000≤(∏p∈X,(1+1/(p:ℚ))) ∧
    (∀{p r : ℕ},p∈X → r∈opts → r.Prime → r∣p+1 → r∈X) ∧
    (∀{p q r : ℕ},p∈X → q∈X → p≠q → r.Prime → r≠2 → r≠65537 → r≠y →
      r∣p+1 → r∣q+1 → False)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem fromPerfect {n y B floorNat : ℕ} (opts divs : List ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ r : ℕ,r∈({65537,y}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core)
    (yl : 40422<y) (yz : y≠65537) (yb : y≤B) (zb : 65537≤B)
    (y2B : B+1<y^2) (capB : B≤1000000000000)
    (op : ∀p∈opts,19423<p ∧ p≤B ∧ p≠65537 ∧ p≠y)
    (check : checkWindow B (y::opts) divs=true)
    (b : ℚ) (sm : b < 1)
    (budget : 2*((10+opts.length:ℕ):ℚ)/(B+1)+12/((B:ℚ)+1)+
      2*((65537:ℚ)/65536*y/(y-1)-1-1/65537-1/y)≤b)
    (fcheck : (floorNat:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-b)) : feasible y floorNat opts := by
  have iy := (rep y).mp (by simp)
  have iz := (rep 65537).mp (by simp)
  have simple (p : ℕ) (hp : p.Prime) (p2 : p≠2) (pz : p≠65537) (py : p≠y) : ¬p^2∣n :=
    fun sq => (by simpa [pz,py] using (rep p).mpr ⟨hp,p2,sq⟩ : False)
  have supp (p : ℕ) (hm : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) (ub : p≤B) :
      p∈core ∨ p∈opts := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hm
    have epos := (pr.dvd_iff_one_le_factorization hn.2.ne').mp d
    have en := mt (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (simple p pr p2 pz py)
    by_cases low : p<49468
    · exact Or.inl (gap p pr p2 d (simple p pr p2 pz py) low)
    · have mem := pairWindowClosure (y::opts) hn known gap simple yl y2B (by simp)
        (fun r pr l u res av sq => checkedWindow _ _ capB check pr l u res av sq)
        p pr d (by rw [show n.factorization p=1 by omega]) (by omega) ub
      exact Or.inr ((List.mem_cons.mp mem).resolve_left py)
  exact pairSimpleConstraints opts hn (by simpa [Nat.factorization_def _ Nat.prime_two] using ha)
    ((iz.1.pow_dvd_iff_le_factorization hn.2.ne').mp iz.2.2) iy.1
    ((iy.1.pow_dvd_iff_le_factorization hn.2.ne').mp iy.2.2) yl yz yb zb simple known op supp budget sm fcheck


private def opts147457 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window147457 : checkWindow 1000000000 (147457::opts147457) [5,7,11,13,17,19,23,31,37,41,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap147457 : ¬feasible 147457 10000201421556 opts147457 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts147457 sub (by decide) (by decide) 10000201421556 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible147457 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,147457}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap147457
  exact fromPerfect opts147457 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window147457 (3397695547737779554817/46694350130987089156292739072)
    (by norm_num) (by norm_num [opts147457]) (by norm_num)

private def opts737281 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,377487871,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window737281 : checkWindow 1000000000 (737281::opts737281) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,89,97,103,113,127,131,181,229,233,373,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap737281 : ¬feasible 737281 10000201404535 opts737281 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts737281 sub (by decide) (by decide) 10000201404535 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible737281 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,737281}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap737281
  exact fromPerfect opts737281 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window737281 (86980275746959420246529/1167352419991058141703705722880)
    (by norm_num) (by norm_num [opts737281]) (by norm_num)

private def opts1032193 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window1032193 : checkWindow 1000000000 (1032193::opts1032193) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,661,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap1032193 : ¬feasible 1032193 10000201424681 opts1032193 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts1032193 sub (by decide) (by decide) 10000201424681 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible1032193 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,1032193}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap1032193
  exact fromPerfect opts1032193 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window1032193 (23696296104081271182263/326858550931823897932965347328)
    (by norm_num) (by norm_num [opts1032193]) (by norm_num)

private def opts1130497 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,578814463,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window1130497 : checkWindow 1000000000 (1130497::opts1130497) [5,7,11,13,17,19,23,31,37,43,47,53,59,61,67,71,79,89,97,103,113,127,131,229,233,373,839,991,1999,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap1130497 : ¬feasible 1130497 10000201404711 opts1130497 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts1130497 sub (by decide) (by decide) 10000201404711 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible1130497 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,1130497}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap1130497
  exact fromPerfect opts1130497 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window1130497 (204454878880479924144641/2744573950418770128666196180992)
    (by norm_num) (by norm_num [opts1130497]) (by norm_num)

private def opts1179649 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,9437191,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,603980287,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window1179649 : checkWindow 10000000000 (1179649::opts1179649) [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,89,97,103,107,113,127,131,157,167,181,199,229,233,241,281,293,373,383,401,463,761,839,911,991,1697,1879,2017,2693,3079,3623,6917,8941,9241,19379,20479,30241] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap1179649 : ¬feasible 1179649 10000202044737 opts1179649 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts1179649 sub (by decide) (by decide) 10000202044737 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m9437191 : 9437191∈X
                  · by_cases m16777183 : 16777183∈X
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      by_cases m33554167 : 33554167∈X
                      · exact high [131071,155383,262147,524287,4194271,9437191,16777183,33554167] (by simp [m131071,m155383,m262147,m524287,m4194271,m9437191,m16777183,m33554167]) (by decide) (by decide) (by decide)
                      · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        by_cases m116916223 : 116916223∈X
                        · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) (by norm_num) (by decide))
                          have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) (by norm_num) (by decide))
                          have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          by_cases m603980287 : 603980287∈X
                          · have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                            have m1073733343 : 1073733343∉X := fun h => m33554167 (need (p:=1073733343) h (by decide) (by norm_num) (by decide))
                            by_cases m1073758207 : 1073758207∈X
                            · have m1108813087 : 1108813087∉X := fun h => clash (p:=1108813087) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                              by_cases m2079620083 : 2079620083∈X
                              · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                by_cases m2147483647 : 2147483647∈X
                                · have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) (by norm_num) (by decide))
                                  exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116917561,277205023,536866807,554410111,636452863,1073733343,1108813087,2147477503,3741361951] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2147477503,m3741361951]) (by decide)
                                · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116917561,277205023,536866807,554410111,636452863,1073733343,1108813087,2147477503,2147483647] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2147477503,m2147483647]) (by decide)
                              · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116917561,277205023,536866807,554410111,636452863,1073733343,1108813087,2079620083,2147477503] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2079620083,m2147477503]) (by decide)
                            · have m1108813087 : 1108813087∉X := fun h => clash (p:=1108813087) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                              exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1073758207,m1108813087]) (by decide)
                          · have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                            have m1073733343 : 1073733343∉X := fun h => m33554167 (need (p:=1073733343) h (by decide) (by norm_num) (by decide))
                            exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116917561,277205023,536866807,554410111,603980287,636452863,1073733343] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116917561,m277205023,m536866807,m554410111,m603980287,m636452863,m1073733343]) (by decide)
                        · by_cases m116917561 : 116917561∈X
                          · have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) (by norm_num) (by decide))
                            have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) (by norm_num) (by decide))
                            have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=116917561) (r:=223) h m116917561 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                            by_cases m603980287 : 603980287∈X
                            · have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                              have m1073733343 : 1073733343∉X := fun h => m33554167 (need (p:=1073733343) h (by decide) (by norm_num) (by decide))
                              by_cases m1073758207 : 1073758207∈X
                              · have m1108813087 : 1108813087∉X := fun h => clash (p:=1108813087) (q:=116917561) (r:=223) h m116917561 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                                by_cases m2079620083 : 2079620083∈X
                                · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                  by_cases m2147483647 : 2147483647∈X
                                  · by_cases m3741361951 : 3741361951∈X
                                    · by_cases m4295032831 : 4295032831∈X
                                      · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=2079620083) (r:=7933) h m2079620083 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                                        exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863,1073733343,1108813087,2147477503,4930645087] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2147477503,m4930645087]) (by decide)
                                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863,1073733343,1108813087,2147477503,4295032831] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2147477503,m4295032831]) (by decide)
                                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863,1073733343,1108813087,2147477503,3741361951] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2147477503,m3741361951]) (by decide)
                                  · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863,1073733343,1108813087,2147477503,2147483647] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2147477503,m2147483647]) (by decide)
                                · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                  exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863,1073733343,1108813087,2079620083,2147477503] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2079620083,m2147477503]) (by decide)
                              · have m1108813087 : 1108813087∉X := fun h => clash (p:=1108813087) (q:=116917561) (r:=223) h m116917561 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                                exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m277205023,m536866807,m554410111,m636452863,m1073733343,m1073758207,m1108813087]) (by decide)
                            · have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                              have m1073733343 : 1073733343∉X := fun h => m33554167 (need (p:=1073733343) h (by decide) (by norm_num) (by decide))
                              exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,277205023,536866807,554410111,603980287,636452863,1073733343] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m277205023,m536866807,m554410111,m603980287,m636452863,m1073733343]) (by decide)
                          · have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) (by norm_num) (by decide))
                            exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023]) (by decide)
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      by_cases m33554167 : 33554167∈X
                      · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313,m67108351]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313,m33554167]) (by decide)
                  · by_cases m16777183 : 16777183∈X
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      exact low [63463,1015423,1048573,8123383,8662657,9437191,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m9437191,m17325313]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,9437191,16777183] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m9437191,m16777183]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible1179649 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,1179649}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap1179649
  exact fromPerfect opts1179649 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window1179649 (313573829950505135236097/29884206724994616568520619589632)
    (by norm_num) (by norm_num [opts1179649]) (by norm_num)

private def opts1376257 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,2752513,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,2455242487,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,19641932767,28983805951,33273350167,34360131583,34360786951,39444906847,43671371257,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,174685485031,180388757503,213848317687,239447164927,274881314803,325863244831,325865498407,349365465037,463740895231,515542442143,532373602687,549766863847,567712300543,628542076927,834314167327]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window1376257 : checkWindow 1000000000000 (1376257::opts1376257) [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,89,97,101,103,107,109,113,127,131,137,151,157,163,167,181,223,229,233,241,251,257,277,281,283,293,331,373,383,401,439,449,461,733,743,761,839,859,883,971,991,1031,1049,1451,1511,1601,1697,1879,1889,2089,2143,2239,2251,2383,2693,2753,2797,3079,3391,3623,3631,3907,3911,4159,4789,5897,6133,6329,6373,6917,8941,9241,10513,13477,18583,19379,20479,20897,21647,22433,23609,24733,27823,28201,30241,33773,34819,46273,69383,83903,90841,96589,115831,146921,156139,195887,204331,283369,440717,447263,453421,598193] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap1376257 : ¬feasible 1376257 10000202143102 opts1376257 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts1376257 sub (by decide) (by decide) 10000202143102 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            by_cases m2752513 : 2752513∈X
            · have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
              have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
              by_cases m8662657 : 8662657∈X
              · have m16777183 : 16777183∉X := fun h => m524287 (need (p:=16777183) h (by decide) (by norm_num) (by decide))
                exact low [131071,155383,524287,1015423,1048573,4194271,8123383,16777183] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271,m8123383,m16777183]) (by decide)
              · exact low [131071,155383,524287,1015423,1048573,4194271,8123383,8662657] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271,m8123383,m8662657]) (by decide)
            · have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
              exact low [131071,155383,524287,1015423,1048573,2752513,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m2752513,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m2752513 : 2752513∈X
                · by_cases m4194271 : 4194271∈X
                  · exact high [131071,155383,262147,524287,2752513,4194271] (by simp [m131071,m155383,m262147,m524287,m2752513,m4194271]) (by decide) (by decide) (by decide)
                  · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                    have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                    by_cases m16777183 : 16777183∈X
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      have m33554167 : 33554167∉X := fun h => m4194271 (need (p:=33554167) h (by decide) (by norm_num) (by decide))
                      by_cases m67108351 : 67108351∈X
                      · exact high [131071,155383,262147,524287,2752513,16777183,67108351] (by simp [m131071,m155383,m262147,m524287,m2752513,m16777183,m67108351]) (by decide) (by decide) (by decide)
                      · by_cases m116916223 : 116916223∈X
                        · exact high [131071,155383,262147,524287,2752513,16777183,116916223] (by simp [m131071,m155383,m262147,m524287,m2752513,m16777183,m116916223]) (by decide) (by decide) (by decide)
                        · by_cases m116917561 : 116917561∈X
                          · exact high [131071,155383,262147,524287,2752513,16777183,116917561] (by simp [m131071,m155383,m262147,m524287,m2752513,m16777183,m116917561]) (by decide) (by decide) (by decide)
                          · have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) (by norm_num) (by decide))
                            have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) (by norm_num) (by decide))
                            have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                            have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                            have m1073733343 : 1073733343∉X := fun h => m33554167 (need (p:=1073733343) h (by decide) (by norm_num) (by decide))
                            by_cases m1073758207 : 1073758207∈X
                            · by_cases m1108813087 : 1108813087∈X
                              · by_cases m2079620083 : 2079620083∈X
                                · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                  by_cases m2147483647 : 2147483647∈X
                                  · have m2455242487 : 2455242487∉X := fun h => clash (p:=2455242487) (q:=1108813087) (r:=223) h m1108813087 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                                    have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) (by norm_num) (by decide))
                                    by_cases m4295032831 : 4295032831∈X
                                    · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=2079620083) (r:=7933) h m2079620083 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                                      exact low [63463,1015423,1048573,4194271,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2147477503,2455242487,3741361951,4930645087] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m2147477503,m2455242487,m3741361951,m4930645087]) (by decide)
                                    · exact low [63463,1015423,1048573,4194271,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2147477503,2455242487,3741361951,4295032831] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m2147477503,m2455242487,m3741361951,m4295032831]) (by decide)
                                  · have m2455242487 : 2455242487∉X := fun h => clash (p:=2455242487) (q:=1108813087) (r:=223) h m1108813087 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                                    exact low [63463,1015423,1048573,4194271,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2147477503,2147483647,2455242487] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m2147477503,m2147483647,m2455242487]) (by decide)
                                · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                  by_cases m2147483647 : 2147483647∈X
                                  · have m2455242487 : 2455242487∉X := fun h => clash (p:=2455242487) (q:=1108813087) (r:=223) h m1108813087 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                                    exact low [63463,1015423,1048573,4194271,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2079620083,2147477503,2455242487] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m2079620083,m2147477503,m2455242487]) (by decide)
                                  · exact low [63463,1015423,1048573,4194271,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2079620083,2147477503,2147483647] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m2079620083,m2147477503,m2147483647]) (by decide)
                              · by_cases m2079620083 : 2079620083∈X
                                · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                  exact low [63463,1015423,1048573,4194271,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1108813087,2147477503] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2147477503]) (by decide)
                                · exact low [63463,1015423,1048573,4194271,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1108813087,2079620083] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2079620083]) (by decide)
                            · by_cases m1108813087 : 1108813087∈X
                              · by_cases m2079620083 : 2079620083∈X
                                · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                  exact low [63463,1015423,1048573,4194271,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,2147477503] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1073758207,m2147477503]) (by decide)
                                · exact low [63463,1015423,1048573,4194271,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,2079620083] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1073758207,m2079620083]) (by decide)
                              · exact low [63463,1015423,1048573,4194271,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1073758207,m1108813087]) (by decide)
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      have m33554167 : 33554167∉X := fun h => m4194271 (need (p:=33554167) h (by decide) (by norm_num) (by decide))
                      exact low [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m16777183,m17325313,m33554167]) (by decide)
                · by_cases m4194271 : 4194271∈X
                  · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                    have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                    by_cases m16777183 : 16777183∈X
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      exact low [63463,1015423,1048573,2752513,8123383,8662657,17325313] (by simp [m63463,m1015423,m1048573,m2752513,m8123383,m8662657,m17325313]) (by decide)
                    · exact low [63463,1015423,1048573,2752513,8123383,8662657,16777183] (by simp [m63463,m1015423,m1048573,m2752513,m8123383,m8662657,m16777183]) (by decide)
                  · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,2752513,4194271,8123383] (by simp [m63463,m1015423,m1048573,m2752513,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible1376257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,1376257}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap1376257
  exact fromPerfect opts1376257 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window1376257 (2671924852589957712252929/4067572089021741021561017673449472)
    (by norm_num) (by norm_num [opts1376257]) (by norm_num)

private def opts1720321 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window1720321 : checkWindow 1000000000 (1720321::opts1720321) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,197,229,233,373,577,839,991,1579,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap1720321 : ¬feasible 1720321 10000201424817 opts1720321 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts1720321 sub (by decide) (by decide) 10000201424817 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible1720321 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,1720321}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap1720321
  exact fromPerfect opts1720321 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window1720321 (9401598690837058601681/129705723915139490551148052480)
    (by norm_num) (by norm_num [opts1720321]) (by norm_num)

private def opts3735553 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window3735553 : checkWindow 1000000000 (3735553::opts3735553) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,1423,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap3735553 : ¬feasible 3735553 10000201424921 opts3735553 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts3735553 sub (by decide) (by decide) 10000201424921 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible3735553 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,3735553}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap3735553
  exact fromPerfect opts3735553 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window3735553 (114307470438750417262619/1577221108208804047815582941184)
    (by norm_num) (by norm_num [opts3735553]) (by norm_num)

private def opts4079617 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8159233,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1044381823,1073733343,1073758207,1108813087,2079620083,2088763903,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window4079617 : checkWindow 100000000000 (4079617::opts4079617) [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,89,97,103,107,109,113,127,131,157,167,181,229,233,277,281,283,293,373,383,401,439,761,839,991,1697,1879,2089,2693,2753,3079,3623,3911,4159,4789,5261,6917,8941,9241,19379,20479,20897,21647,24733,27823,28201,30241,33773,69383,90841,96589,115831] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap4079617 : ¬feasible 4079617 10000202132143 opts4079617 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts4079617 sub (by decide) (by decide) 10000202132143 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  by_cases m8159233 : 8159233∈X
                  · have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                    by_cases m16777183 : 16777183∈X
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      by_cases m33554167 : 33554167∈X
                      · exact high [131071,155383,262147,524287,4194271,8159233,16777183,33554167] (by simp [m131071,m155383,m262147,m524287,m4194271,m8159233,m16777183,m33554167]) (by decide) (by decide) (by decide)
                      · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        by_cases m116916223 : 116916223∈X
                        · exact high [131071,155383,262147,524287,4194271,8159233,16777183,116916223] (by simp [m131071,m155383,m262147,m524287,m4194271,m8159233,m16777183,m116916223]) (by decide) (by decide) (by decide)
                        · by_cases m116917561 : 116917561∈X
                          · exact high [131071,155383,262147,524287,4194271,8159233,16777183,116917561] (by simp [m131071,m155383,m262147,m524287,m4194271,m8159233,m16777183,m116917561]) (by decide) (by decide) (by decide)
                          · have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) (by norm_num) (by decide))
                            have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) (by norm_num) (by decide))
                            have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                            have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                            by_cases m1044381823 : 1044381823∈X
                            · have m1073733343 : 1073733343∉X := fun h => m33554167 (need (p:=1073733343) h (by decide) (by norm_num) (by decide))
                              by_cases m1073758207 : 1073758207∈X
                              · by_cases m1108813087 : 1108813087∈X
                                · by_cases m2079620083 : 2079620083∈X
                                  · by_cases m2088763903 : 2088763903∈X
                                    · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                      by_cases m2147483647 : 2147483647∈X
                                      · have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) (by norm_num) (by decide))
                                        by_cases m4295032831 : 4295032831∈X
                                        · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=2079620083) (r:=7933) h m2079620083 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                                          have m5091590143 : 5091590143∉X := fun h => clash (p:=5091590143) (q:=1108813087) (r:=155383) h m1108813087 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                                          exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2147477503,3741361951,4930645087,5091590143] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m2147477503,m3741361951,m4930645087,m5091590143]) (by decide)
                                        · have m4930645087 : 4930645087∉X := fun h => clash (p:=4930645087) (q:=2079620083) (r:=7933) h m2079620083 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                                          exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2147477503,3741361951,4295032831,4930645087] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m2147477503,m3741361951,m4295032831,m4930645087]) (by decide)
                                      · have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) (by norm_num) (by decide))
                                        exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2147477503,2147483647,3741361951] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m2147477503,m2147483647,m3741361951]) (by decide)
                                    · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                      by_cases m2147483647 : 2147483647∈X
                                      · have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) (by norm_num) (by decide))
                                        exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2088763903,2147477503,3741361951] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m2088763903,m2147477503,m3741361951]) (by decide)
                                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2088763903,2147477503,2147483647] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m2088763903,m2147477503,m2147483647]) (by decide)
                                  · by_cases m2088763903 : 2088763903∈X
                                    · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                      by_cases m2147483647 : 2147483647∈X
                                      · have m3741361951 : 3741361951∉X := fun h => m116917561 (need (p:=3741361951) h (by decide) (by norm_num) (by decide))
                                        exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2079620083,2147477503,3741361951] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m2079620083,m2147477503,m3741361951]) (by decide)
                                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2079620083,2147477503,2147483647] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m2079620083,m2147477503,m2147483647]) (by decide)
                                    · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                      exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,2079620083,2088763903,2147477503] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m2079620083,m2088763903,m2147477503]) (by decide)
                                · by_cases m2079620083 : 2079620083∈X
                                  · by_cases m2088763903 : 2088763903∈X
                                    · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                      exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1108813087,2147477503] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2147477503]) (by decide)
                                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1108813087,2088763903] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2088763903]) (by decide)
                                  · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1108813087,2079620083] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2079620083]) (by decide)
                              · by_cases m1108813087 : 1108813087∈X
                                · by_cases m2079620083 : 2079620083∈X
                                  · by_cases m2088763903 : 2088763903∈X
                                    · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                      exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,2147477503] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1073758207,m2147477503]) (by decide)
                                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,2088763903] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1073758207,m2088763903]) (by decide)
                                  · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,2079620083] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1073758207,m2079620083]) (by decide)
                                · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1073758207,m1108813087]) (by decide)
                            · have m1073733343 : 1073733343∉X := fun h => m33554167 (need (p:=1073733343) h (by decide) (by norm_num) (by decide))
                              by_cases m1073758207 : 1073758207∈X
                              · by_cases m1108813087 : 1108813087∈X
                                · by_cases m2079620083 : 2079620083∈X
                                  · by_cases m2088763903 : 2088763903∈X
                                    · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                      exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1044381823,1073733343,2147477503] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1044381823,m1073733343,m2147477503]) (by decide)
                                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1044381823,1073733343,2088763903] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1044381823,m1073733343,m2088763903]) (by decide)
                                  · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1044381823,1073733343,2079620083] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1044381823,m1073733343,m2079620083]) (by decide)
                                · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1044381823,1073733343,1108813087] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1044381823,m1073733343,m1108813087]) (by decide)
                              · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1044381823,1073733343,1073758207] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351,m116916223,m116917561,m277205023,m536866807,m554410111,m636452863,m1044381823,m1073733343,m1073758207]) (by decide)
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      by_cases m33554167 : 33554167∈X
                      · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313,m67108351]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313,m33554167]) (by decide)
                  · have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                    by_cases m16777183 : 16777183∈X
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      exact low [63463,1015423,1048573,8123383,8159233,8662657,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8159233,m8662657,m17325313]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8159233,8662657,16777183] (by simp [m63463,m1015423,m1048573,m8123383,m8159233,m8662657,m16777183]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  by_cases m8159233 : 8159233∈X
                  · have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                    exact low [63463,1015423,1048573,4194271,8123383,8662657] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657]) (by decide)
                  · exact low [63463,1015423,1048573,4194271,8123383,8159233] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8159233]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible4079617 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,4079617}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap4079617
  exact fromPerfect opts4079617 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window4079617 (6266430413530021085145089/3574169723152777754626370360573952)
    (by norm_num) (by norm_num [opts4079617]) (by norm_num)

private def opts4423681 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,566231167,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window4423681 : checkWindow 1000000000 (4423681::opts4423681) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,239,373,839,991,1531,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap4423681 : ¬feasible 4423681 10000201404934 opts4423681 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts4423681 sub (by decide) (by decide) 10000201404934 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible4423681 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,4423681}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap4423681
  exact fromPerfect opts4423681 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window4423681 (3129686487774419126307329/42024639620050949947306310369280)
    (by norm_num) (by norm_num [opts4423681]) (by norm_num)

private def opts4620289 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,591396991,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window4620289 : checkWindow 1000000000 (4620289::opts4620289) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,1787,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap4620289 : ¬feasible 4620289 10000201404937 opts4620289 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts4620289 sub (by decide) (by decide) 10000201404937 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible4620289 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,4620289}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap4620289
  exact fromPerfect opts4620289 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window4620289 (3414049058130833449798145/45843174334666448465335274176512)
    (by norm_num) (by norm_num [opts4620289]) (by norm_num)

private def opts4816897 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,154140703,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window4816897 : checkWindow 1000000000 (4816897::opts4816897) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap4816897 : ¬feasible 4816897 10000201404940 opts4816897 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts4816897 sub (by decide) (by decide) 10000201404940 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible4816897 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,4816897}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap4816897
  exact fromPerfect opts4816897 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window4816897 (530110665273439733339063/7118247468483735224821487763456)
    (by norm_num) (by norm_num [opts4816897]) (by norm_num)

private def opts5308417 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window5308417 : checkWindow 1000000000 (5308417::opts5308417) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,1523,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap5308417 : ¬feasible 5308417 10000201424946 opts5308417 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts5308417 sub (by decide) (by decide) 10000201424946 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible5308417 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,5308417}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap5308417
  exact fromPerfect opts5308417 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window5308417 (4385645945814821095000577/60515478772891265052727786340352)
    (by norm_num) (by norm_num [opts5308417]) (by norm_num)

private def opts6144001 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,49152007,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window6144001 : checkWindow 10000000000 (6144001::opts6144001) [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67,71,73,89,97,103,107,113,127,131,157,167,181,229,233,281,373,383,401,761,839,991,1697,1879,2017,2693,3079,3623,6917,8941,9241,19379,20479,30241] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap6144001 : ¬feasible 6144001 10000202046967 opts6144001 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts6144001 sub (by decide) (by decide) 10000202046967 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313]) (by decide)
                  · exact low [63463,1015423,1048573,8123383,8662657,16777183] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible6144001 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,6144001}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap6144001
  exact fromPerfect opts6144001 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window6144001 (8326029222625767215162369/810660434456976402477591035904000)
    (by norm_num) (by norm_num [opts6144001]) (by norm_num)

private def opts6537217 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,13074433,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,5831197117,7482616927,7482723967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window6537217 : checkWindow 10000000000 (6537217::opts6537217) [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67,71,73,83,89,97,103,107,113,127,131,157,167,181,229,233,281,373,383,401,761,839,991,1697,1879,2017,2693,3079,3623,6917,8941,9241,19379,20479,30241] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap6537217 : ¬feasible 6537217 10000202044970 opts6537217 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts6537217 sub (by decide) (by decide) 10000202044970 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m13074433 : 13074433∈X
                  · by_cases m16777183 : 16777183∈X
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      by_cases m33554167 : 33554167∈X
                      · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        by_cases m116916223 : 116916223∈X
                        · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) (by norm_num) (by decide))
                          have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) (by norm_num) (by decide))
                          have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          by_cases m1073733343 : 1073733343∈X
                          · by_cases m1073758207 : 1073758207∈X
                            · have m1108813087 : 1108813087∉X := fun h => clash (p:=1108813087) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                              by_cases m2079620083 : 2079620083∈X
                              · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561,277205023,536866807,554410111,636452863,1108813087,2147477503] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561,m277205023,m536866807,m554410111,m636452863,m1108813087,m2147477503]) (by decide)
                              · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561,277205023,536866807,554410111,636452863,1108813087,2079620083] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561,m277205023,m536866807,m554410111,m636452863,m1108813087,m2079620083]) (by decide)
                            · have m1108813087 : 1108813087∉X := fun h => clash (p:=1108813087) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                              exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561,277205023,536866807,554410111,636452863,1073758207,1108813087] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561,m277205023,m536866807,m554410111,m636452863,m1073758207,m1108813087]) (by decide)
                          · by_cases m1073758207 : 1073758207∈X
                            · have m1108813087 : 1108813087∉X := fun h => clash (p:=1108813087) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                              exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561,277205023,536866807,554410111,636452863,1073733343,1108813087] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087]) (by decide)
                            · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561,m277205023,m536866807,m554410111,m636452863,m1073733343,m1073758207]) (by decide)
                        · by_cases m116917561 : 116917561∈X
                          · have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) (by norm_num) (by decide))
                            have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) (by norm_num) (by decide))
                            have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=116917561) (r:=223) h m116917561 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                            have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                            by_cases m1073733343 : 1073733343∈X
                            · by_cases m1073758207 : 1073758207∈X
                              · have m1108813087 : 1108813087∉X := fun h => clash (p:=1108813087) (q:=116917561) (r:=223) h m116917561 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                                by_cases m2079620083 : 2079620083∈X
                                · have m2147477503 : 2147477503∉X := fun h => m1048573 (need (p:=2147477503) h (by decide) (by norm_num) (by decide))
                                  exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,277205023,536866807,554410111,636452863,1108813087,2147477503] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223,m277205023,m536866807,m554410111,m636452863,m1108813087,m2147477503]) (by decide)
                                · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,277205023,536866807,554410111,636452863,1108813087,2079620083] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223,m277205023,m536866807,m554410111,m636452863,m1108813087,m2079620083]) (by decide)
                              · have m1108813087 : 1108813087∉X := fun h => clash (p:=1108813087) (q:=116917561) (r:=223) h m116917561 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                                exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,277205023,536866807,554410111,636452863,1073758207,1108813087] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223,m277205023,m536866807,m554410111,m636452863,m1073758207,m1108813087]) (by decide)
                            · by_cases m1073758207 : 1073758207∈X
                              · have m1108813087 : 1108813087∉X := fun h => clash (p:=1108813087) (q:=116917561) (r:=223) h m116917561 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                                exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,277205023,536866807,554410111,636452863,1073733343,1108813087] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223,m277205023,m536866807,m554410111,m636452863,m1073733343,m1108813087]) (by decide)
                              · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,277205023,536866807,554410111,636452863,1073733343,1073758207] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223,m277205023,m536866807,m554410111,m636452863,m1073733343,m1073758207]) (by decide)
                          · have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) (by norm_num) (by decide))
                            exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,116917561,277205023] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223,m116917561,m277205023]) (by decide)
                      · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351]) (by decide)
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                  · by_cases m16777183 : 16777183∈X
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      exact low [63463,1015423,1048573,8123383,8662657,13074433,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m13074433,m17325313]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,13074433,16777183] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m13074433,m16777183]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible6537217 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,6537217}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap6537217
  exact fromPerfect opts6537217 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window6537217 (9609133503259620542866433/917745426222186804480561226186752)
    (by norm_num) (by norm_num [opts6537217]) (by norm_num)

private def opts6635521 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,212336671,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window6635521 : checkWindow 1000000000 (6635521::opts6635521) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap6635521 : ¬feasible 6635521 10000201404958 opts6635521 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts6635521 sub (by decide) (by decide) 10000201404958 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible6635521 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,6635521}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap6635521
  exact fromPerfect opts6635521 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window6635521 (7041571262018518214199809/94555432020170565908335133982720)
    (by norm_num) (by norm_num [opts6635521]) (by norm_num)

private def opts6782977 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,13565953,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3025207741,3472884223,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window6782977 : checkWindow 10000000000 (6782977::opts6782977) [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,89,97,103,107,113,127,131,137,157,167,181,229,233,281,373,383,401,587,761,839,991,1697,1879,2017,2693,3079,3623,6917,8941,9241,19379,20479,30241] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap6782977 : ¬feasible 6782977 10000202042972 opts6782977 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts6782977 sub (by decide) (by decide) 10000202042972 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m13565953 : 13565953∈X
                  · by_cases m16777183 : 16777183∈X
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      by_cases m33554167 : 33554167∈X
                      · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        by_cases m116916223 : 116916223∈X
                        · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) (by norm_num) (by decide))
                          have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) (by norm_num) (by decide))
                          have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561,277205023,536866807,554410111,636452863] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561,m277205023,m536866807,m554410111,m636452863]) (by decide)
                        · by_cases m116917561 : 116917561∈X
                          · have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) (by norm_num) (by decide))
                            have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) (by norm_num) (by decide))
                            have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=116917561) (r:=223) h m116917561 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                            have m636452863 : 636452863∉X := fun h => clash (p:=636452863) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                            exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,277205023,536866807,554410111,636452863] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223,m277205023,m536866807,m554410111,m636452863]) (by decide)
                          · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223,m116917561]) (by decide)
                      · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351]) (by decide)
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                  · by_cases m16777183 : 16777183∈X
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      exact low [63463,1015423,1048573,8123383,8662657,13565953,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m13565953,m17325313]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,13565953,16777183] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m13565953,m16777183]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible6782977 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,6782977}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap6782977
  exact fromPerfect opts6782977 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window6782977 (10542644118924758217450497/988045892933899747739829515845632)
    (by norm_num) (by norm_num [opts6782977]) (by norm_num)

private def opts8159233 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window8159233 : checkWindow 1000000000 (8159233::opts8159233) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap8159233 : ¬feasible 8159233 10000201424967 opts8159233 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts8159233 sub (by decide) (by decide) 10000201424967 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible8159233 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,8159233}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap8159233
  exact fromPerfect opts8159233 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window8159233 (10360719642729089286392321/142966771545563551745892780343296)
    (by norm_num) (by norm_num [opts8159233]) (by norm_num)

private def opts8257537 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16515073,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window8257537 : checkWindow 10000000000 (8257537::opts8257537) [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67,71,73,89,97,103,107,113,127,131,157,167,181,229,233,281,373,383,401,761,839,991,1697,1879,2017,2693,3079,3623,6917,8941,9241,19379,20479,30241] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap8257537 : ¬feasible 8257537 10000202046980 opts8257537 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts8257537 sub (by decide) (by decide) 10000202046980 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16515073 : 16515073∈X
                  · by_cases m16777183 : 16777183∈X
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      by_cases m33554167 : 33554167∈X
                      · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        by_cases m116916223 : 116916223∈X
                        · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561]) (by decide)
                        · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                  · by_cases m16777183 : 16777183∈X
                    · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                      exact low [63463,1015423,1048573,8123383,8662657,16515073,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16515073,m17325313]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,16515073,16777183] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16515073,m16777183]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible8257537 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,8257537}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap8257537
  exact fromPerfect opts8257537 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window8257537 (15037709423698297609643009/1464325065533089162799785665626112)
    (by norm_num) (by norm_num [opts8257537]) (by norm_num)

private def opts8650753 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,69206023,116916223,116917561,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window8650753 : checkWindow 1000000000 (8650753::opts8650753) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap8650753 : ¬feasible 8650753 10000201404969 opts8650753 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts8650753 sub (by decide) (by decide) 10000201404969 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m69206023 : 69206023∈X
                      · by_cases m116916223 : 116916223∈X
                        · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) (by norm_num) (by decide))
                          have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) (by norm_num) (by decide))
                          have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561,277205023,536866807,554410111] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561,m277205023,m536866807,m554410111]) (by decide)
                        · by_cases m116917561 : 116917561∈X
                          · have m277205023 : 277205023∉X := fun h => m8662657 (need (p:=277205023) h (by decide) (by norm_num) (by decide))
                            have m536866807 : 536866807∉X := fun h => m67108351 (need (p:=536866807) h (by decide) (by norm_num) (by decide))
                            have m554410111 : 554410111∉X := fun h => clash (p:=554410111) (q:=116917561) (r:=223) h m116917561 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                            exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,277205023,536866807,554410111] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223,m277205023,m536866807,m554410111]) (by decide)
                          · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223,m116917561]) (by decide)
                      · by_cases m116916223 : 116916223∈X
                        · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,69206023,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m69206023,m116917561]) (by decide)
                        · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,69206023,116916223] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m69206023,m116916223]) (by decide)
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167,m67108351]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible8650753 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,8650753}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap8650753
  exact fromPerfect opts8650753 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window8650753 (1087998558181824334997923/14610045938045195710571149787136)
    (by norm_num) (by norm_num [opts8650753]) (by norm_num)

private def opts9093121 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window9093121 : checkWindow 1000000000 (9093121::opts9093121) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,683,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap9093121 : ¬feasible 9093121 10000201424971 opts9093121 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts9093121 sub (by decide) (by decide) 10000201424971 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible9093121 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,9093121}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap9093121
  exact fromPerfect opts9093121 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window9093121 (12868112827830269459450369/177567052350006710340759658168320)
    (by norm_num) (by norm_num [opts9093121]) (by norm_num)

private def opts9338881 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window9338881 : checkWindow 1000000000 (9338881::opts9338881) [5,7,11,13,17,19,23,29,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,383,839,991,2017,2693,3079,10253] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap9338881 : ¬feasible 9338881 10000201424972 opts9338881 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts9338881 sub (by decide) (by decide) 10000201424972 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible9338881 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,9338881}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap9338881
  exact fromPerfect opts9338881 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window9338881 (714372069582898874292251/9857630342984120527046490193920)
    (by norm_num) (by norm_num [opts9338881]) (by norm_num)

private def opts10027009 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,20054017,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window10027009 : checkWindow 10000000000 (10027009::opts10027009) [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67,71,73,89,97,103,107,113,127,131,157,167,181,229,233,271,281,373,383,401,761,839,991,1697,1879,2017,2179,2693,3079,3469,3623,6917,8941,9241,19379,20479,30241] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap10027009 : ¬feasible 10027009 10000202046987 opts10027009 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts10027009 sub (by decide) (by decide) 10000202046987 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m20054017 : 20054017∈X
                    · by_cases m33554167 : 33554167∈X
                      · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,20054017] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m20054017]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible10027009 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,10027009}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap10027009
  exact fromPerfect opts10027009 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window10027009 (22171520088549311066924033/2159132320893539633327282640125952)
    (by norm_num) (by norm_num [opts10027009]) (by norm_num)

private def opts10223617 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,327155743,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window10223617 : checkWindow 1000000000 (10223617::opts10223617) [5,7,11,13,17,19,23,29,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap10223617 : ¬feasible 10223617 10000201404974 opts10223617 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts10223617 sub (by decide) (by decide) 10000201404974 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible10223617 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,10223617}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap10223617
  exact fromPerfect opts10223617 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window10223617 (1285806952939804176138437/17266417619712389156749971554304)
    (by norm_num) (by norm_num [opts10223617]) (by norm_num)

private def opts11304961 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,361758751,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window11304961 : checkWindow 1000000000 (11304961::opts11304961) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap11304961 : ¬feasible 11304961 10000201404977 opts11304961 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts11304961 sub (by decide) (by decide) 10000201404977 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible11304961 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,11304961}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap11304961
  exact fromPerfect opts11304961 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window11304961 (20438378364212984698751489/274457176543592154358094978088960)
    (by norm_num) (by norm_num [opts11304961]) (by norm_num)

private def opts11599873 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window11599873 : checkWindow 1000000000 (11599873::opts11599873) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap11599873 : ¬feasible 11599873 10000201424978 opts11599873 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts11599873 sub (by decide) (by decide) 10000201424978 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible11599873 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,11599873}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap11599873
  exact fromPerfect opts11599873 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window11599873 (20940690434579638475737601/288963456907274955476807498858496)
    (by norm_num) (by norm_num [opts11599873]) (by norm_num)

private def opts12042241 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window12042241 : checkWindow 1000000000 (12042241::opts12042241) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap12042241 : ¬feasible 12042241 10000201424979 opts12042241 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts12042241 sub (by decide) (by decide) 10000201424979 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible12042241 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,12042241}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap12042241
  exact fromPerfect opts12042241 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window12042241 (3224040824872873042006967/44489041136400178453831137361920)
    (by norm_num) (by norm_num [opts12042241]) (by norm_num)

private def opts12484609 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,399507487,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window12484609 : checkWindow 1000000000 (12484609::opts12484609) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,1499,1931,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap12484609 : ¬feasible 12484609 10000201404980 opts12484609 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts12484609 sub (by decide) (by decide) 10000201404980 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible12484609 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,12484609}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap12484609
  exact fromPerfect opts12484609 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window12484609 (24926235182388301658704385/334723611604730053303158442033152)
    (by norm_num) (by norm_num [opts12484609]) (by norm_num)

private def opts13664257 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,27328513,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window13664257 : checkWindow 10000000000 (13664257::opts13664257) [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67,71,73,89,97,103,107,113,127,131,157,167,181,229,233,281,293,373,383,401,599,761,839,991,1697,1879,2017,2693,3079,3623,6917,8941,9241,19379,20479,30241] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap13664257 : ¬feasible 13664257 10000202046995 opts13664257 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts13664257 sub (by decide) (by decide) 10000202046995 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313]) (by decide)
                  · exact low [63463,1015423,1048573,8123383,8662657,16777183] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible13664257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,13664257}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap13664257
  exact fromPerfect opts13664257 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window13664257 (41170871641371862700581889/4009668825887489432083372254953472)
    (by norm_num) (by norm_num [opts13664257]) (by norm_num)

private def opts14155777 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,28311553,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window14155777 : checkWindow 10000000000 (14155777::opts14155777) [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67,71,73,89,97,103,107,113,127,131,157,167,181,229,233,281,373,383,401,467,761,839,991,1031,1697,1879,2017,2693,3079,3119,3623,6917,8941,9241,19379,20479,30241] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap14155777 : ¬feasible 14155777 10000202046996 opts14155777 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts14155777 sub (by decide) (by decide) 10000202046996 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313]) (by decide)
                  · exact low [63463,1015423,1048573,8123383,8662657,16777183] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible14155777 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,14155777}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap14155777
  exact fromPerfect opts14155777 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window14155777 (44185740060434065845511169/4303322424425476917399834467500032)
    (by norm_num) (by norm_num [opts14155777]) (by norm_num)

private def opts14499841 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window14499841 : checkWindow 1000000000 (14499841::opts14499841) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap14499841 : ¬feasible 14499841 10000201424984 opts14499841 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts14499841 sub (by decide) (by decide) 10000201424984 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible14499841 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,14499841}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap14499841
  exact fromPerfect opts14499841 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window14499841 (32719588254913532838496769/451505393632956002804490609623040)
    (by norm_num) (by norm_num [opts14499841]) (by norm_num)

private def opts14942209 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,29884417,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window14942209 : checkWindow 10000000000 (14942209::opts14942209) [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67,71,73,89,97,103,107,113,127,131,157,167,181,229,233,281,337,359,373,383,401,593,761,839,991,1697,1879,2017,2693,3079,3623,6917,8941,9241,19379,20479,30241] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap14942209 : ¬feasible 14942209 10000202046997 opts14942209 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts14942209 sub (by decide) (by decide) 10000202046997 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313]) (by decide)
                  · exact low [63463,1015423,1048573,8123383,8662657,16777183] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible14942209 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,14942209}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap14942209
  exact fromPerfect opts14942209 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window14942209 (49231093349348472582956033/4794751201980378122753610300260352)
    (by norm_num) (by norm_num [opts14942209]) (by norm_num)

private def opts15974401 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,31948801,33554167,63897601,67108351,116916223,116917561,127795201,127795207,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,8178892927]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window15974401 : checkWindow 10000000000 (15974401::opts15974401) [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67,71,73,89,97,103,107,113,127,131,157,167,181,229,233,281,373,383,389,401,761,839,991,1279,1697,1879,2017,2693,3079,3623,6917,7963,8941,9241,13367,19379,20479,30241] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap15974401 : ¬feasible 15974401 10000202038998 opts15974401 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts15974401 sub (by decide) (by decide) 10000202038998 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m31948801 : 31948801∈X
                    · by_cases m33554167 : 33554167∈X
                      · by_cases m63897601 : 63897601∈X
                        · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          by_cases m116916223 : 116916223∈X
                          · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                            exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561]) (by decide)
                          · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223]) (by decide)
                        · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                          exact low [63463,1015423,1048573,8123383,8662657,17325313,63897601,67108351] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m63897601,m67108351]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,31948801] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m31948801]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible15974401 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,15974401}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap15974401
  exact fromPerfect opts15974401 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window15974401 (60651005074575609784787969/5480063988044580653853657425510400)
    (by norm_num) (by norm_num [opts15974401]) (by norm_num)

private def opts16760833 : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,134086663,277205023,536866807,554410111,636452863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window16760833 : checkWindow 1000000000 (16760833::opts16760833) [5,7,11,13,17,19,23,31,37,43,47,53,59,67,71,79,89,97,103,113,127,131,229,233,373,839,991,2017,2693,3079] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap16760833 : ¬feasible 16760833 10000201404986 opts16760833 := by
  rintro ⟨X,sub,hi,lo,need,clash⟩
  have low := belowWeightWindow X opts16760833 sub (by decide) (by decide) 10000201404986 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide)
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide)
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
            have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) (by norm_num) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271]) (by decide)
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) (r:=7933) h m63463 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide)
          · exact low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide)
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide)
            · by_cases m1048573 : 1048573∈X
              · exact high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide)
              · by_cases m4194271 : 4194271∈X
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  have m8662657 : 8662657∉X := fun h => clash (p:=8662657) (q:=155383) (r:=19423) h m155383 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    by_cases m33554167 : 33554167∈X
                    · have m67108351 : 67108351∉X := fun h => clash (p:=67108351) (q:=4194271) (r:=131071) h m4194271 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                      by_cases m116916223 : 116916223∈X
                      · have m116917561 : 116917561∉X := fun h => clash (p:=116917561) (q:=116916223) (r:=223) h m116916223 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
                        exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116917561] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116917561]) (by decide)
                      · exact low [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m67108351,m116916223]) (by decide)
                    · exact low [63463,1015423,1048573,8123383,8662657,17325313,33554167] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m17325313,m33554167]) (by decide)
                  · have m17325313 : 17325313∉X := fun h => m8662657 (need (p:=17325313) h (by decide) (by norm_num) (by decide))
                    exact low [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m8123383,m8662657,m16777183,m17325313]) (by decide)
                · have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) (by norm_num) (by decide))
                  exact low [63463,1015423,1048573,4194271,8123383] (by simp [m63463,m1015423,m1048573,m4194271,m8123383]) (by decide)
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun h => m524287 (need (p:=1048573) h (by decide) (by norm_num) (by decide))
              exact low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide)
            · exact low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide)
        · exact low [63463,262147] (by simp [m63463,m262147]) (by decide)
      · exact low [63463,155383] (by simp [m63463,m155383]) (by decide)
    · exact low [63463,131071] (by simp [m63463,m131071]) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible16760833 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,16760833}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈core,p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : False := by
  apply gap16760833
  exact fromPerfect opts16760833 _ hn rep known ha gap (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) window16760833 (371286333228993597047753/4985885426539156360456543666176)
    (by norm_num) (by norm_num [opts16760833]) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem excluded_high_partners {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r : ℕ,r∈({65537,y}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (ha : 48≤padicValNat 2 n)
    (gap : ∀p : ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 →
      p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ)) :
    y∉([147457,737281,1032193,1130497,1179649,1376257,1720321,3735553,4079617,4423681,4620289,4816897,5308417,6144001,6537217,6635521,6782977,8159233,8257537,8650753,9093121,9338881,10027009,10223617,11304961,11599873,12042241,12484609,13664257,14155777,14499841,14942209,15974401,16760833]:List ℕ) := by
  intro h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact impossible147457 hn rep known ha gap
  · exact impossible737281 hn rep known ha gap
  · exact impossible1032193 hn rep known ha gap
  · exact impossible1130497 hn rep known ha gap
  · exact impossible1179649 hn rep known ha gap
  · exact impossible1376257 hn rep known ha gap
  · exact impossible1720321 hn rep known ha gap
  · exact impossible3735553 hn rep known ha gap
  · exact impossible4079617 hn rep known ha gap
  · exact impossible4423681 hn rep known ha gap
  · exact impossible4620289 hn rep known ha gap
  · exact impossible4816897 hn rep known ha gap
  · exact impossible5308417 hn rep known ha gap
  · exact impossible6144001 hn rep known ha gap
  · exact impossible6537217 hn rep known ha gap
  · exact impossible6635521 hn rep known ha gap
  · exact impossible6782977 hn rep known ha gap
  · exact impossible8159233 hn rep known ha gap
  · exact impossible8257537 hn rep known ha gap
  · exact impossible8650753 hn rep known ha gap
  · exact impossible9093121 hn rep known ha gap
  · exact impossible9338881 hn rep known ha gap
  · exact impossible10027009 hn rep known ha gap
  · exact impossible10223617 hn rep known ha gap
  · exact impossible11304961 hn rep known ha gap
  · exact impossible11599873 hn rep known ha gap
  · exact impossible12042241 hn rep known ha gap
  · exact impossible12484609 hn rep known ha gap
  · exact impossible13664257 hn rep known ha gap
  · exact impossible14155777 hn rep known ha gap
  · exact impossible14499841 hn rep known ha gap
  · exact impossible14942209 hn rep known ha gap
  · exact impossible15974401 hn rep known ha gap
  · exact impossible16760833 hn rep known ha gap

end UnitaryHighPartner

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n y perf rep known gap ext mass ha phase sieve yl yu cap y65 ey n8191 excl supplier e65 high divides hy
  apply False.elim
  apply UnitaryHighPartner.excluded_high_partners perf rep known ha _ hy
  intro p hp h2 hd hs hl
  have choices := (gap p hp hd hs hl).resolve_left h2
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using choices
