import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-! The forced prime 18144462977 must receive at least 214 units of valuation from
odd components outside its known source 2424833. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private theorem prime_of_certificate {p g : ℕ} {F : List (ℕ × ℕ)}
    (hfac : p - 1 = (F.map (fun x => x.1 ^ x.2)).prod)
    (hpow : (g : ZMod p) ^ (p - 1) = 1)
    (hF : ∀ x ∈ F, x.1.Prime ∧ (g : ZMod p) ^ ((p - 1) / x.1) ≠ 1) :
    p.Prime := by
  refine lucas_primality p (g : ZMod p) hpow (fun q hq hd => ?_)
  rw [hfac] at hd
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hxprime, hxpow⟩ := hF x hx
  have heq := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqy)
  exact heq.symm ▸ hxpow

private theorem prime_521153 : Nat.Prime 521153 := by
  refine prime_of_certificate (g := 3) (F := [(2, 6), (17, 1), (479, 1)]) (by norm_num) ?_ ?_
  · rw [show 521153 - 1 = 521152 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (521153 - 1) / (2 : ℕ) = 260576 by norm_num]
      have h : ((3 : ℕ) : ZMod 521153) ^ 260576 = ((521152 : ℕ) : ZMod 521153) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (521153 - 1) / (17 : ℕ) = 30656 by norm_num]
      have h : ((3 : ℕ) : ZMod 521153) ^ 30656 = ((165881 : ℕ) : ZMod 521153) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (521153 - 1) / (479 : ℕ) = 1088 by norm_num]
      have h : ((3 : ℕ) : ZMod 521153) ^ 1088 = ((499166 : ℕ) : ZMod 521153) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_141753617 : Nat.Prime 141753617 := by
  refine prime_of_certificate (g := 5) (F := [(2, 4), (17, 1), (521153, 1)]) (by norm_num) ?_ ?_
  · rw [show 141753617 - 1 = 141753616 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (141753617 - 1) / (2 : ℕ) = 70876808 by norm_num]
      have h : ((5 : ℕ) : ZMod 141753617) ^ 70876808 = ((141753616 : ℕ) : ZMod 141753617) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (141753617 - 1) / (17 : ℕ) = 8338448 by norm_num]
      have h : ((5 : ℕ) : ZMod 141753617) ^ 8338448 = ((58708983 : ℕ) : ZMod 141753617) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨prime_521153, ?_⟩
      rw [show (141753617 - 1) / (521153 : ℕ) = 272 by norm_num]
      have h : ((5 : ℕ) : ZMod 141753617) ^ 272 = ((31928892 : ℕ) : ZMod 141753617) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_18144462977 : Nat.Prime 18144462977 := by
  refine prime_of_certificate (g := 3) (F := [(2, 7), (141753617, 1)]) (by norm_num) ?_ ?_
  · rw [show 18144462977 - 1 = 18144462976 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (18144462977 - 1) / (2 : ℕ) = 9072231488 by norm_num]
      have h : ((3 : ℕ) : ZMod 18144462977) ^ 9072231488 = ((18144462976 : ℕ) : ZMod 18144462977) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨prime_141753617, ?_⟩
      rw [show (18144462977 - 1) / (141753617 : ℕ) = 128 by norm_num]
      have h : ((3 : ℕ) : ZMod 18144462977) ^ 128 = ((6186678712 : ℕ) : ZMod 18144462977) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem odd_pow_add_one_int (z : ℤ) (k : ℕ) :
    (z + 1) ^ 2 ∣ z ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * (z + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨z ^ 2 * c + ((2 * (k : ℤ) + 1) * (z - 1) - 1), ?_⟩
    push_cast
    linear_combination z ^ 2 * hc

private theorem exists_quot_mod {z e : ℕ} (he : Odd e) :
    ∃ Q : ℕ, 1 + z ^ e = (z + 1) * Q ∧ Q % (z + 1) = e % (z + 1) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨Q, hQ⟩ := Odd.nat_add_dvd_pow_add_pow z 1 (n := 2 * k + 1) ⟨k, rfl⟩
  rw [one_pow] at hQ
  refine ⟨Q, by linarith, ?_⟩
  obtain ⟨c, hc⟩ := odd_pow_add_one_int (z : ℤ) k
  have hQ' : ((z : ℤ)) ^ (2 * k + 1) + 1 = ((z : ℤ) + 1) * Q := by exact_mod_cast hQ
  have hz1 : ((z : ℤ) + 1) ≠ 0 := by positivity
  have h2 : (Q : ℤ) - (2 * (k : ℤ) + 1) = ((z : ℤ) + 1) * c := by
    apply mul_left_cancel₀ hz1
    linear_combination hc - hQ'
  have h3 : (Q : ℤ) ≡ ((2 * k + 1 : ℕ) : ℤ) [ZMOD ((z + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-c, by push_cast; linarith⟩
  exact Int.natCast_modEq_iff.mp h3

set_option maxHeartbeats 1500000 in
private theorem stage {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p%3=2) (xo : Odd x) (x3 : x%3=1) (seed : p ∣ x+1) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r%3=2 ∧ r ∣ x^(p^(j+1))+1 ∧
      orderOf (-(x : ZMod r)) = p^(j+1) ∧ 2*p^(j+1) ∣ r-1 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let y := x^(p^j)
  have oo : Odd p := hp.odd_of_ne_two hp2
  have yd : p ∣ y+1 := seed.trans (by simpa only [one_pow] using ((oo.pow (n:=j)).nat_add_dvd_pow_add_pow x 1))
  have yo : Odd y := xo.pow
  have y3 : y%3=1 := by dsimp [y]; rw [Nat.pow_mod,x3,one_pow]; decide
  obtain ⟨Q,eqQ,cong⟩ := exists_quot_mod (z:=y) oo
  have Q0 : Q ≠ 0 := by rintro rfl; simp at eqQ
  have qr : ∀ t, t ∣ y+1 → Q ≡ p [MOD t] :=
    fun _ h => Nat.ModEq.of_dvd h cong
  have Qodd : Q%2=1 := Eq.trans (qr 2 (by have := Nat.odd_iff.mp yo; omega)) (Nat.odd_iff.mp oo)
  have Q3 : Q%3=1 := by
    have h := congrArg (· % 3) eqQ
    change (1+y^p)%3 = ((y+1)*Q)%3 at h
    have lhs : (1+y^p)%3=2 := by rw [Nat.add_mod,Nat.pow_mod,y3,one_pow]; decide
    rw [lhs,Nat.mul_mod,show (y+1)%3=2 by omega] at h
    exact (show ∀ t : Fin 3, 2=(2*t.val)%3 → t.val=1 by decide) ⟨Q%3,Nat.mod_lt _ (by decide)⟩ h
  have lift := padicValNat.pow_add_pow (p:=p) (x:=y) (y:=1) oo yd
    (fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr yd)) oo
  rw [one_pow,add_comm (y^p),eqQ,padicValNat.mul (by positivity) Q0,padicValNat_self] at lift
  have vQ : padicValNat p Q = 1 := by omega
  have prime_dvd_Q : p ∣ Q := (dvd_iff_padicValNat_ne_zero Q0).mpr (by omega : padicValNat p Q ≠ 0)
  obtain ⟨b,hb⟩ := prime_dvd_Q
  have b3 : b%3=2 := by
    rw [hb,Nat.mul_mod,hp3] at Q3
    exact (show ∀ t : Fin 3, (2*t.val)%3=1 → t.val=2 by decide) ⟨b%3,Nat.mod_lt _ (by decide)⟩ Q3
  obtain ⟨r,rp,rdb,r3⟩ := exists_prime_mod3 b b3
  letI : Fact r.Prime := ⟨rp⟩
  have rdQ : r ∣ Q := hb ▸ dvd_mul_of_dvd_right rdb p
  have r2 : r≠2 := by rintro rfl; omega
  have distinct : r≠p := by
    intro eqr
    subst r
    have sqd : p^2 ∣ Q := by rw [hb,pow_two]; exact Nat.mul_dvd_mul_left p rdb
    have := (padicValNat_dvd_iff_le Q0).mp sqd
    omega
  have newp : r ∣ x^(p^(j+1))+1 := by
    rw [pow_succ p,pow_mul,add_comm,eqQ]
    exact dvd_mul_of_dvd_right rdQ _
  have old : ¬ r ∣ y+1 := fun h => distinct ((Nat.prime_dvd_prime_iff_eq rp hp).mp
    (((qr r h).dvd_iff (dvd_refl r)).mp rdQ))
  have sign (i : ℕ) : (-(x : ZMod r))^(p^i)=1 ↔ r ∣ x^(p^i)+1 := by
    rw [(oo.pow).neg_pow,← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  have stop : (-(x : ZMod r))^(p^j)≠1 := fun h => old ((sign j).mp h)
  have endp := (sign (j+1)).mpr newp
  have ord := orderOf_eq_prime_pow stop endp
  have nz : -(x : ZMod r) ≠ 0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ hp.ne_zero)] at endp
    exact zero_ne_one endp
  have dv := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at dv
  have d2 : 2 ∣ r-1 := by have := rp.eq_two_or_odd; omega
  exact ⟨r,rp,r2,r3,newp,ord,(oo.pow.coprime_two_left).mul_dvd_of_dvd_of_dvd d2 dv⟩


-- Removing the base P from the sum leaves at least 214 valuation units.
private theorem contribution_cap {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hge : ∀ q ∈ S, 2626 ≤ q) (h5 : 5 ∣ n)
    (hpS : 2424833 ∈ S) (hrS : 18144462977 ∈ S) (hsml : ∃ z ∈ S, z ≤ 1100219) (he : n.factorization 2424833 % 32 = 16) :
    (1 + 2424833^n.factorization 2424833).factorization 18144462977 + 2 ≤ S.card := by
  classical
  letI : Fact (Nat.Prime 18144462977) := ⟨prime_18144462977⟩
  have hp := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS _).mp hpS).2.2
  obtain ⟨z,zm,zle⟩ := hsml
  let D : Finset ℕ := {2424833,18144462977,z}
  let x : ℕ := 2424833^16
  let m := n.factorization 2424833 / 16
  have em : n.factorization 2424833 = 16*m := by dsimp [m]; omega
  have mo : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  let k := m.factorization 18144462977
  have kd : 18144462977^k ∣ m := Nat.ordProj_dvd _ _
  have sd : 18144462977 ∣ x+1 := by decide
  have xo : Odd x := (show Odd (2424833:ℕ) by decide).pow
  have x3 : x%3=1 := by decide
  have layers (j : Fin k) : ∃ r ∈ S \ D, orderOf (-(x : ZMod r)) = 18144462977^(j.val+1) := by
    obtain ⟨r,rp,r2,r3,rd,ro,rwide⟩ := stage prime_18144462977 (by decide) (by decide) xo x3 sd j
    have dv : 18144462977^(j.val+1) ∣ m :=
      (pow_dvd_pow _ (by omega : j.val+1 ≤ k)).trans kd
    obtain ⟨c,hc⟩ := dv
    have co : Odd c := (Nat.odd_mul.mp (hc ▸ mo)).2
    have link : x^(18144462977^(j.val+1))+1 ∣ x^m+1 := by
      rw [hc,pow_mul]
      simpa only [one_pow] using co.nat_add_dvd_pow_add_pow (x^(18144462977^(j.val+1))) 1
    have rn : r ∣ n := by
      apply component_divisor hn prime_F9_1 hp (rp.coprime_iff_not_dvd.mpr ?_)
      · rw [em,pow_mul]; exact rd.trans link
      · intro h
        exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
    have wide : 18144462977 ∣ r-1 :=
      (dvd_pow_self _ (Nat.succ_ne_zero _)).trans ((dvd_mul_left _ _).trans rwide)
    have r5 : r ≠ 5 := by rintro rfl; norm_num at wide
    have neverOdd := excluded_residue_pair hn hS hge rp rn (r:=5) (q:=3) (d:=1)
      (by decide) (by decide) h5 (by decide) r5 (by decide) (by decide) (by decide)
      (by decide) (by rw [pow_one]; omega)
    have vpos := rp.factorization_pos_of_dvd hn.2.ne' rn
    have rm := (hS r).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    have large : 18144462977 < r := by
      exact (Nat.le_sub_one_iff_lt rp.pos).mp (Nat.le_of_dvd (Nat.sub_pos_of_lt rp.one_lt) wide)
    exact ⟨r,Finset.mem_sdiff.mpr ⟨rm,by clear * - large zle; simp only [D,Finset.mem_insert,Finset.mem_singleton]; omega⟩,ro⟩
  choose f fm fo using layers
  let F : Fin k → ↥(S \ D) := fun j => ⟨f j, fm j⟩
  have inj : Function.Injective F := by
    intro i j eqv
    have eqr : f i=f j := congrArg Subtype.val eqv
    have h := fo i
    rw [eqr,fo j] at h
    have := Nat.pow_right_injective (by decide : 2 ≤ 18144462977) h
    apply Fin.ext
    omega
  have bound : k ≤ (S \ D).card := by simpa using Fintype.card_le_of_injective F inj
  have Dsub : D ⊆ S := by
    intro a ha
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    exacts [hpS,hrS,zm]
  have Dsize : D.card=3 := by simp [D,show 2424833≠z by omega,show 18144462977≠z by omega]
  have card := Finset.card_sdiff_add_card_eq_card Dsub
  rw [Dsize] at card
  have vbase : padicValNat 18144462977 (x+1) = 1 := by
    have nz : x+1 ≠ 0 := by positivity
    have lo := (padicValNat_dvd_iff_le nz).mp (show 18144462977^1 ∣ x+1 by simpa using sd)
    have nd : ¬18144462977^2 ∣ x+1 := by decide
    have hi := mt (padicValNat_dvd_iff_le (n:=2) nz).mpr nd
    clear * - lo hi
    omega
  have lte := padicValNat.pow_add_pow (p:=18144462977) (x:=x) (y:=1) (by decide) sd
    (show ¬18144462977 ∣ x by decide) mo
  rw [one_pow,vbase] at lte
  rw [Nat.factorization_def _ prime_18144462977,em,pow_mul,add_comm 1,show (2424833:ℕ)^16=x by rfl,lte]
  dsimp only [k] at bound
  rw [Nat.factorization_def _ prime_18144462977] at bound
  omega

private theorem count_linear {n : ℕ} {S T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hp : 2424833 ∈ S) (hr : 18144462977 ∈ S) (hcard : S.card ≤ 44)
    (hT : ∀ q ∈ T, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 2424833 ∧ q ≠ 18144462977)
    (lower : 214 ≤ ∑ q ∈ T, (1+q^n.factorization q).factorization 18144462977)
    (small : ∀ q ∈ T, (1+q^n.factorization q).factorization 18144462977 < 4) :
    30 ≤ (T.filter (fun q => n.factorization q = 1 ∧ 18144462977 ∣ q+1)).card := by
  classical
  let f := fun q => (1+q^n.factorization q).factorization 18144462977
  let U := T.filter (fun q => f q ≠ 0)
  let L := T.filter (fun q => n.factorization q = 1 ∧ 18144462977 ∣ q+1)
  let R := (S.erase 2424833).erase 18144462977
  have bound := Finset.sum_le_card_nsmul U f 3 (fun q hq => by
    have := small q (Finset.mem_filter.mp hq).1
    change (1+q^n.factorization q).factorization 18144462977 ≤ 3
    omega)
  change ∑ q ∈ T.filter (fun q => f q ≠ 0), f q ≤ U.card • (3:ℕ) at bound
  rw [Finset.sum_filter_ne_zero, smul_eq_mul] at bound
  have sub : U ⊆ L ∪ R := by
    intro q qm
    have ⟨qt,pos⟩ := Finset.mem_filter.mp qm
    obtain ⟨qmem,q2,qp,qr⟩ := hT q qt
    have prime := Nat.prime_of_mem_primeFactors qmem
    have vpos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qmem)
    by_cases h : n.factorization q = 1
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qt,h,?_⟩)
      by_contra nd
      apply pos
      simp only [f,h,pow_one,add_comm 1 q]
      exact Nat.factorization_eq_zero_of_not_dvd nd
    · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨qr,Finset.mem_erase.mpr ⟨qp,?_⟩⟩)
      exact (hS q).mpr ⟨prime,q2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  have cnt := (Finset.card_le_card sub).trans (Finset.card_union_le L R)
  have h1 := Finset.card_erase_add_one hp
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨(by decide : 18144462977≠2424833),hr⟩)
  change 214 ≤ ∑ q ∈ T, f q at lower
  change 30 ≤ L.card
  dsimp only [R] at cnt
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    let r : ℕ := 18144462977
    let P : ℕ := 2424833
    let T := ((n.primeFactors.erase 2).erase P).erase r
    let w := fun q => (1+q^v q).factorization r
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (v z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ a →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    a % 1024 = 512 →
    P ^ 4 ∣ n → v P % 16 ≠ 8 →
    (v P % 32 = 16 ∧
      (43789121 ^ 2 ∣ n ∧ 2 ∣ v 43789121 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ v p).factorization 43789121) =
          v 43789121) ∧
      (r ^ 256 ∣ n ∧ 256 ∣ v r ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ v p).factorization r) =
          v r) ∧
      (530343671647873 ^ 8 ∣ n ∧ 8 ∣ v 530343671647873 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ v p).factorization 530343671647873) =
          v 530343671647873)) →
    w P + 2 ≤ S.card →
    214 ≤ ∑ q ∈ T, w q →
    (∃ q ∈ T, v q = 1 ∧ r^4 ∣ q+1) →
    a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    let r : ℕ := 18144462977
    let P : ℕ := 2424833
    let T := ((n.primeFactors.erase 2).erase P).erase r
    let w := fun q => (1+q^v q).factorization r
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (v z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ a →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    a % 1024 = 512 →
    P ^ 4 ∣ n → v P % 16 ≠ 8 →
    (v P % 32 = 16 ∧
      (43789121 ^ 2 ∣ n ∧ 2 ∣ v 43789121 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ v p).factorization 43789121) =
          v 43789121) ∧
      (r ^ 256 ∣ n ∧ 256 ∣ v r ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ v p).factorization r) =
          v r) ∧
      (530343671647873 ^ 8 ∣ n ∧ 8 ∣ v 530343671647873 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ v p).factorization 530343671647873) =
          v 530343671647873)) →
    w P + 2 ≤ S.card →
    214 ≤ ∑ q ∈ T, w q →
    (∃ q ∈ S, q ≠ P ∧ q ≠ r ∧ r^4 ∣ 1+q^v q) →
    a ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    let r : ℕ := 18144462977
    let P : ℕ := 2424833
    let T := ((n.primeFactors.erase 2).erase P).erase r
    let w := fun q => (1+q^v q).factorization r
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (v z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ a →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    a % 1024 = 512 →
    P ^ 4 ∣ n → v P % 16 ≠ 8 →
    (v P % 32 = 16 ∧
      (43789121 ^ 2 ∣ n ∧ 2 ∣ v 43789121 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ v p).factorization 43789121) =
          v 43789121) ∧
      (r ^ 256 ∣ n ∧ 256 ∣ v r ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ v p).factorization r) =
          v r) ∧
      (530343671647873 ^ 8 ∣ n ∧ 8 ∣ v 530343671647873 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ v p).factorization 530343671647873) =
          v 530343671647873)) →
    w P + 2 ≤ S.card →
    214 ≤ ∑ q ∈ T, w q →
    (∀ q ∈ T, w q < 4) →
    30 ≤ (T.filter (fun q => v q = 1 ∧ r ∣ q+1)).card →
    a ≤ A

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C),?_⟩
  intro n hn ns S hS adm hprod ha h3 h5 h7 h19 hAll h16 h64 h31 hSmall h223 h607 hlo hthick
    hc2 hc44 hge hsml h512 hP he16 blocks
  have hpS := (hS 2424833).mpr ⟨prime_F9_1,by decide,(pow_dvd_pow _ (by decide : 2 ≤ 4)).trans hP⟩
  have hR := blocks.2.2.1
  have hrS := (hS 18144462977).mpr ⟨prime_18144462977,by decide,
    (pow_dvd_pow _ (by decide : 2 ≤ 256)).trans hR.1⟩
  have cap := contribution_cap hn hS hge h5 hpS hrS hsml blocks.1
  let r : ℕ := 18144462977
  let U := n.primeFactors.erase 2
  let T := (U.erase 2424833).erase r
  let f := fun q => (1+q^n.factorization q).factorization r
  have pd : 2424833 ∣ n := (dvd_pow_self _ (by decide : 4 ≠ 0)).trans hP
  have rd : r ∣ n := (dvd_pow_self _ (by decide : 256 ≠ 0)).trans hR.1
  have pm : 2424833 ∈ U := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨prime_F9_1,pd,hn.2.ne'⟩⟩
  have rm : r ∈ U.erase 2424833 := Finset.mem_erase.mpr ⟨by decide,Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨prime_18144462977,rd,hn.2.ne'⟩⟩⟩
  have er : 256 ≤ n.factorization r := (prime_18144462977.pow_dvd_iff_le_factorization hn.2.ne').mp hR.1
  have zero : f r = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have d : r ∣ r^n.factorization r := dvd_pow_self _ (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 256) er))
    exact prime_18144462977.not_dvd_one ((Nat.dvd_add_iff_left d).mpr h)
  have rem : 214 ≤ ∑ q ∈ T, f q := by
    have balance : ∑ q ∈ U, f q = n.factorization r := hR.2.2
    rw [← Finset.sum_erase_add _ _ pm,← Finset.sum_erase_add _ _ rm,zero,add_zero] at balance
    change (∑ q ∈ T, f q) + f 2424833 = n.factorization r at balance
    change f 2424833 + 2 ≤ S.card at cap
    clear * - er hc44 cap balance
    omega
  have memT : ∀ q ∈ T, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 2424833 ∧ q ≠ r := by
    intro q h
    obtain ⟨qr,h1⟩ := Finset.mem_erase.mp h
    obtain ⟨qp,h2⟩ := Finset.mem_erase.mp h1
    obtain ⟨q2,hm⟩ := Finset.mem_erase.mp h2
    exact ⟨hm,q2,qp,qr⟩
  by_cases heavy : ∃ q ∈ T, 4 ≤ f q
  · obtain ⟨q,qt,qval⟩ := heavy
    obtain ⟨qm,q2,qp,qr⟩ := memT q qt
    have qpr := Nat.prime_of_mem_primeFactors qm
    have qpos := qpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qm)
    have srcpos : 1+q^n.factorization q ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (Nat.zero_lt_one) _)
    have fourth : 18144462977^4 ∣ 1+q^n.factorization q :=
      (prime_18144462977.pow_dvd_iff_le_factorization srcpos).mpr qval
    by_cases h : n.factorization q = 1
    · have lin : 18144462977^4 ∣ q+1 := by simpa only [h,pow_one,add_comm 1 q] using fourth
      exact (hA n hn ns S hS adm hprod ha h3 h5 h7 h19 hAll h16 h64 h31 hSmall h223 h607 hlo hthick
        hc2 hc44 hge hsml h512 hP he16 blocks cap rem ⟨q,qt,h,lin⟩).trans (le_max_left _ _)
    · have qs := (hS q).mpr ⟨qpr,q2,(qpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - qpos h; omega)⟩
      exact (hB n hn ns S hS adm hprod ha h3 h5 h7 h19 hAll h16 h64 h31 hSmall h223 h607 hlo hthick
        hc2 hc44 hge hsml h512 hP he16 blocks cap rem ⟨q,qs,qp,qr,fourth⟩).trans ((le_max_left B C).trans (le_max_right _ _))
  · have small : ∀ q ∈ T, f q < 4 := fun q hq => Nat.lt_of_not_ge (fun h => heavy ⟨q,hq,h⟩)
    have count := count_linear hn hS hpS hrS hc44 memT rem small
    exact (hC n hn ns S hS adm hprod ha h3 h5 h7 h19 hAll h16 h64 h31 hSmall h223 h607 hlo hthick
        hc2 hc44 hge hsml h512 hP he16 blocks cap rem small count).trans ((le_max_right B C).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
