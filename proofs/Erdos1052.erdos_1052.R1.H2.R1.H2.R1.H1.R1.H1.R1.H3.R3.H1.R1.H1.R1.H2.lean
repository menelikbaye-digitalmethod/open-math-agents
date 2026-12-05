import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1_H1_R1

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R3.H1 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R3.H1.R1.H1.R1.H2.

-- Credit: @Dolcruz

/-! A repeated prime at most 80000 must receive an odd supplier. The reciprocal
unitary factors give a lower bound on the simple-prime paths. A finite order
certificate and a geometric bound on all larger roots contradict it when every
small repeated prime divides the binary successor. The common-height observation
appears in desk notes 240772 and 243053. The parent supplies the unitary product. -/

namespace E1052ResiduePaths

theorem sum_le_roots (T : Finset ℕ) (budget cost : ℕ → ℚ)
    (unique : ∀ r∈T, ∀ p∈T, ∀ q∈T, r∣p+1 → r∣q+1 → p=q)
    (pos : ∀ q∈T, cost q ≤ budget q)
    (edge_bound : ∀ r∈T, ∀ q∈T, r∣q+1 → budget q ≤ budget r-cost r) :
    (∑ q∈T, cost q) ≤ ∑ q∈T.filter (fun q => ∀ r∈T, ¬r∣q+1), budget q := by
  classical
  let root := fun q : ℕ => ∀ r∈T, ¬r∣q+1
  let N := T.filter (fun q => ¬root q)
  let g := fun q : ℕ => if h : ∃r∈T,r∣q+1 then h.choose else 0
  let C := fun q : ℕ => budget q-cost q
  have spec {q : ℕ} (h : q∈N) : g q∈T ∧ g q∣q+1 := by
    have ex := (Finset.mem_filter.mp h).2
    dsimp [root] at ex
    push Not at ex
    simpa only [g,dif_pos ex] using ex.choose_spec
  have inj : Set.InjOn g (↑N) := by
    intro p hp q hq eq
    exact unique _ (spec hp).1 _ (Finset.mem_filter.mp hp).1 _ (Finset.mem_filter.mp hq).1
      (spec hp).2 (eq ▸ (spec hq).2)
  have mass : (∑q∈N,budget q) ≤ ∑q∈T,C q := calc
    _ ≤ ∑q∈N,C (g q) := by
      apply Finset.sum_le_sum
      intro q h
      have hq := (Finset.mem_filter.mp h).1
      obtain ⟨hg,div⟩ := spec h
      exact edge_bound _ hg q hq div
    _ = ∑q∈N.image g,C q := (Finset.sum_image inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro q h; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h; exact (spec hx).1)
      (fun q h _ => sub_nonneg.mpr (pos q h))
  have split := Finset.sum_filter_add_sum_filter_not T root budget
  change (∑q∈T.filter root,budget q)+(∑q∈N,budget q)=∑q∈T,budget q at split
  simp only [C,Finset.sum_sub_distrib] at mass
  change _ ≤ ∑q∈T.filter root,budget q
  linarith
end E1052ResiduePaths

namespace E1052DirectCapacity

/-- An upper bound for the contribution of a path, in units of 1/(q-1).
A failed fastest step has to use a multiplier at least jump q. -/
def credit (alive : ℕ → Bool) (jump : ℕ → ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 2
  | d+1, q =>
    if alive (2*q-1) then 1 + credit alive jump d (2*q-1)/2
    else 1 + 2/(jump q : ℚ)

theorem credit_bounds (alive : ℕ → Bool) {jump : ℕ → ℕ} (hj : ∀ q, 4 ≤ jump q) :
    ∀ d q, 1 ≤ credit alive jump d q ∧ credit alive jump d q ≤ 2 := by
  intro d
  induction d with
  | zero => intro q; norm_num [credit]
  | succ d ih =>
    intro q
    have lo : (4:ℚ) ≤ jump q := by exact_mod_cast hj q
    have pos : (0:ℚ) < jump q := by linarith
    have bound : (2:ℚ)/(jump q:ℚ) ≤ 1 := (div_le_one pos).mpr (by linarith)
    simp only [credit]
    split
    · obtain ⟨l,r⟩ := ih (2*q-1)
      constructor <;> linarith
    · constructor <;> linarith [div_nonneg (by norm_num : (0:ℚ)≤2) pos.le]

theorem deeper (alive : ℕ → Bool) {jump : ℕ → ℕ} (hj : ∀ q, 4 ≤ jump q) :
    ∀ d q, credit alive jump (d+1) q ≤ credit alive jump d q := by
  intro d
  induction d with
  | zero => intro q; exact (credit_bounds alive hj 1 q).2
  | succ d ih =>
    intro q
    change (if alive (2*q-1) then 1+credit alive jump (d+1) (2*q-1)/2 else 1+2/(jump q:ℚ)) ≤
      (if alive (2*q-1) then 1+credit alive jump d (2*q-1)/2 else 1+2/(jump q:ℚ))
    split
    · linarith [ih (2*q-1)]
    · exact le_rfl

theorem delayed_allowance (alive : ℕ → Bool) {jump : ℕ → ℕ}
    (hj : ∀ q, 4 ≤ jump q) (d q : ℕ) :
    1+2/(jump q:ℚ) ≤ credit alive jump d q := by
  have lo : (4:ℚ) ≤ jump q := by exact_mod_cast hj q
  have lim : (2:ℚ)/(jump q:ℚ) ≤ 1/2 := by
    apply (div_le_iff₀ (by linarith : (0:ℚ)<jump q)).mpr
    linarith
  cases d with
  | zero => simp only [credit]; linarith
  | succ d =>
    simp only [credit]
    split
    · linarith [(credit_bounds alive hj d (2*q-1)).1]
    · exact le_rfl

theorem forest (T : Finset ℕ) (alive : ℕ → Bool) (jump : ℕ → ℕ)
    (hj : ∀ q, 4 ≤ jump q) (d : ℕ)
    (good : ∀ q∈T, 1<q ∧ alive q=true)
    (unique : ∀ r∈T, ∀ p∈T, ∀ q∈T, r∣p+1 → r∣q+1 → p=q)
    (step : ∀ r∈T, ∀ q∈T, r∣q+1 → q+1=2*r ∨ jump r*r≤q+1) :
    (∑ q∈T, 1/((q:ℚ)+1)) ≤ ∑ q∈T.filter (fun q => ∀ r∈T, ¬r∣q+1),
      credit alive jump d q/((q:ℚ)-1) := by
  apply E1052ResiduePaths.sum_le_roots T (fun q => credit alive jump d q/((q:ℚ)-1)) _ unique
  · intro q hq
    have pos : 1<(q:ℚ) := by exact_mod_cast (good q hq).1
    apply (one_div_le_one_div_of_le (by linarith : (0:ℚ)<q-1)
      (by linarith : (q:ℚ)-1 ≤ q+1)).trans
    exact div_le_div_of_nonneg_right (credit_bounds alive hj d q).1 (by linarith)
  · intro r hr q hq div
    have rp : 1<(r:ℚ) := by exact_mod_cast (good r hr).1
    have qp : 1<(q:ℚ) := by exact_mod_cast (good q hq).1
    have small : 1/((r:ℚ)+1) ≤ 1/((r:ℚ)-1) := one_div_le_one_div_of_le (by linarith) (by linarith)
    suffices H : credit alive jump d q/((q:ℚ)-1) ≤ (credit alive jump d r-1)/((r:ℚ)-1) by
      rw [sub_div] at H
      linarith
    apply (div_le_div_iff₀ (by linarith : (0:ℚ)<q-1) (by linarith : (0:ℚ)<r-1)).mpr
    rcases step r hr q hq div with eq|gap
    · have qe : 2*r-1=q := by omega
      have rat : (q:ℚ)+1=2*r := by exact_mod_cast eq
      have scale : credit alive jump d q ≤ 2*(credit alive jump d r-1) := by
        cases d with
        | zero => norm_num [credit]
        | succ d =>
          change _ ≤ 2*((if alive (2*r-1) then 1+credit alive jump d (2*r-1)/2 else 1+2/(jump r:ℚ))-1)
          rw [qe,(good q hq).2]
          simp only [if_true]
          linarith [deeper alive hj d q]
      rw [show (q:ℚ)-1=2*((r:ℚ)-1) by linarith]
      nlinarith [mul_nonneg (sub_nonneg.mpr scale) (sub_nonneg.mpr rp.le)]
    · have jl : (4:ℚ)≤jump r := by exact_mod_cast hj r
      have jp : (0:ℚ)<jump r := by linarith
      have gc : (jump r:ℚ)*r≤q+1 := by exact_mod_cast gap
      have dist : (jump r:ℚ)*((r:ℚ)-1)≤q-1 := by linarith
      have rent := delayed_allowance alive hj d r
      have scale : (2:ℚ)≤(credit alive jump d r-1)*(jump r:ℚ) :=
        (div_le_iff₀ jp).mp (by linarith)
      have cr := (credit_bounds alive hj d r).1
      have cq := (credit_bounds alive hj d q).2
      nlinarith [mul_nonneg (sub_nonneg.mpr cq) (sub_nonneg.mpr rp.le),
        mul_nonneg (sub_nonneg.mpr scale) (sub_nonneg.mpr rp.le),
        mul_nonneg (sub_nonneg.mpr cr) (sub_nonneg.mpr dist)]

end E1052DirectCapacity

namespace E1052DirectOrder

theorem binary_test {p a h j u v : ℕ} (pp : p.Prime) (p2 : 2 < p)
    (shape : a=2^h*v) (oddv : Odd v) (split : p-1=2^j*u) (oddu : Odd u)
    (direct : p∣2^a+1) :
    2^(h+1) ∣ p-1 ∧ (2:ZMod p)^(2^h*u) = -1 := by
  let : Fact p.Prime := ⟨pp⟩
  have nz : (2:ZMod p) ≠ 0 := by
    intro eq
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq)
    exact (not_le_of_gt p2) (Nat.le_of_dvd (by decide : 0<2) dv)
  have neg : (2:ZMod p)^a = -1 := by
    have eq := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr direct
    push_cast at eq
    exact eq_neg_of_add_eq_zero_left eq
  have neg_ne : (-1:ZMod p) ≠ 1 := by
    intro eq
    apply nz
    linear_combination -eq
  have initial : ((2:ZMod p)^v)^(2^h) = -1 := by simpa [←pow_mul,mul_comm,shape] using neg
  have ord : orderOf ((2:ZMod p)^v) = 2^(h+1) := by
    apply orderOf_eq_prime_pow (p:=2) (n:=h)
    · rw [initial]
      exact neg_ne
    · rw [pow_succ,pow_mul,initial]
      norm_num
  constructor
  · simpa [ord] using ZMod.orderOf_dvd_card_sub_one (pow_ne_zero v nz)
  · let y : ZMod p := (2:ZMod p)^(2^h*u)
    have oddpow : y^v = -1 := by
      have eq : 2^h*u*v=a*u := by rw [shape]; ring
      rw [show y^v=(2:ZMod p)^(a*u) by simp only [y,←pow_mul,eq],pow_mul,neg,oddu.neg_one_pow]
    have killed : y^(2^j)=1 := by
      have eq : 2^h*u*2^j=(p-1)*2^h := by rw [split]; ring
      rw [show y^(2^j)=(2:ZMod p)^((p-1)*2^h) by simp only [y,←pow_mul,eq],
        pow_mul,orderOf_dvd_iff_pow_eq_one.mp (ZMod.orderOf_dvd_card_sub_one nz),one_pow]
    have other : y^(2*v)=1 := by rw [mul_comm,pow_mul,oddpow]; norm_num
    have ord2 : orderOf y ∣ 2^j := orderOf_dvd_of_pow_eq_one killed
    have cop : (orderOf y).Coprime v :=
      ((Nat.coprime_two_left.mpr oddv).pow_left j).of_dvd_left ord2
    have sq : y^2 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (cop.dvd_of_dvd_mul_right (orderOf_dvd_of_pow_eq_one other))
    obtain ⟨w,hw⟩ := oddv
    rwa [hw,pow_succ,pow_mul,sq,one_pow,one_mul] at oddpow

end E1052DirectOrder

/-! Integer certificates for the six-exponent, two-vertex bound on direct
repeated primes. The score is in units of 1/768 and the excess in units of
1/100000000. Only 37 candidate bases need a separate order test. -/
namespace E1052DirectTable

def wheel : ℕ :=
  124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890

def stepScore (q : ℕ) : ℕ :=
  if q.gcd wheel ≠ 1 then 0 else if (2*q-1).gcd wheel ≠ 1 then 5 else 8

def score (s : ℕ) : ℕ :=
  if s%3=1 then
    16+96*stepScore (2*s-1)+24*stepScore (8*s-1)+6*stepScore (32*s-1)
  else
    8+48*stepScore (4*s-1)+12*stepScore (16*s-1)+3*stepScore (64*s-1)

def exceptional : List ℕ :=
  [2113,2273,2593,2657,3041,3137,3169,4481,4673,4801,5153,7297,7681,9281,
   9377,10177,10657,11681,12577,13249,13441,13537,13729,15937,16417,17761,
   18049,19489,20641,21601,24097,27361,30529,34369,34849,41281,44449]

def allowance (s a k price boundary : ℕ) : Bool :=
  decide (4*s < 4*(k+2)+2097*(k+3) ∨
    100000000*(10*a-768*price) ≤ boundary*7680*s)

def ordinaryRow (s : ℕ) : Bool :=
  if s<2100 ∨ s.gcd wheel ≠ 1 ∨ s∈exceptional then true else
  let a := score s
  allowance s a 1 0 3579 && allowance s a 3 1 1928 &&
  allowance s a 4 2 1417 && allowance s a 6 5 1042 &&
  allowance s a 8 6 917 && allowance s a 11 13 42

theorem wheel_factor : wheel ∣ Nat.factorial 499 := by decide +kernel

theorem outside_small_primes {s : ℕ} (pp : s.Prime) (hs : 499<s) :
    s.Coprime wheel := by
  apply pp.coprime_iff_not_dvd.mpr
  intro dv
  exact (not_le_of_gt hs) ((pp.dvd_factorial).mp (dv.trans wheel_factor))

private theorem scan : ∀ block : Fin 50, ∀ i : Fin 50,
    ordinaryRow (32*(50*block.val+i.val)+1) = true := by decide +kernel

theorem ordinary {s : ℕ} (hi : s≤80000) (residue : s%32=1) :
    ordinaryRow s=true := by
  have ix : s/32<2500 := by omega
  have row := scan ⟨s/32/50,by omega⟩ ⟨s/32%50,Nat.mod_lt _ (by decide)⟩
  change ordinaryRow (32*(50*(s/32/50)+(s/32%50))+1)=true at row
  rwa [show 32*(50*(s/32/50)+(s/32%50))+1=s by omega] at row

def directRows : List (ℕ × ℕ × ℕ) :=
  [(4673,4,248),(7297,5,496),(7681,7,496),(13249,4,496),
   (15937,4,496),(18049,5,496),(34369,4,646),(41281,4,688)]

private theorem tagged_scores : ∀ row∈directRows, score row.1=row.2.2 := by decide +kernel

def twoPart (s : ℕ) : ℕ := (s-1).gcd 65536
def oddPart (s : ℕ) : ℕ := (s-1)/twoPart s

theorem splits : ∀ s∈exceptional,
    s-1=2^(twoPart s).log2*oddPart s ∧ oddPart s % 2 = 1 := by decide +kernel

def squareResidue (s u : ℕ) : ℕ → ℕ
  | 0 => 2^u % s
  | h+1 => (squareResidue s u h)^2 % s

theorem square_cast (s u h : ℕ) :
    (squareResidue s u h : ZMod s) = (2:ZMod s)^(2^h*u) := by
  induction h with
  | zero => simp [squareResidue]
  | succ h ih =>
    simp only [squareResidue, ZMod.natCast_mod, Nat.cast_pow, ih, ←pow_mul]
    congr 1
    rw [pow_succ]
    ring

private theorem heightTable : ∀ s∈exceptional, ∀ i : Fin 12,
    (squareResidue s (oddPart s) (i.val+4) : ZMod s) = -1 →
    (s,i.val+4,score s)∈directRows := by decide +kernel

theorem compatible {s h : ℕ} (mem : s∈exceptional) (h0 : 4≤h) (hs : 1<s)
    (dv : 2^(h+1)∣s-1) (neg : (2:ZMod s)^(2^h*oddPart s) = -1) :
    (s,h,score s)∈directRows := by
  have top : ∀ p∈exceptional, p≤80000 := by decide +kernel
  have small := top s mem
  have hi : h<16 := by
    by_contra! big
    have powbound : (2:ℕ)^17 ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.le_of_dvd (by omega : 0<s-1) dv
    norm_num at powbound
    omega
  have eq : h-4+4=h := by omega
  have row := heightTable s mem ⟨h-4,by omega⟩
  simpa [eq] using row (by simpa [eq,square_cast] using neg)

def price (k : ℕ) : ℕ :=
  if k≤2 then 0 else if k=3 then 1 else if k≤5 then 2 else
  if k≤7 then 5 else if k≤10 then 6 else 13

def threshold (k : ℕ) : ℕ :=
  if k≤2 then 3579 else if k=3 then 1928 else if k≤5 then 1417 else
  if k≤7 then 1042 else if k≤10 then 917 else 42

def budget (k : ℕ) : ℕ :=
  [8851,12430,12545,11415,12832,7209,8251,7336,8253,9170,462,504,
   546,588,630,672,714,756,798,840][k-1]?.getD 0

def extra (k h : ℕ) (r : ℕ × ℕ × ℕ) : ℕ :=
  let s := r.1
  if r.2.1≠h ∨ 4*s<4*(k+2)+2097*(k+3) then 0 else
  let num := 100000000*(10*r.2.2-768*price k)
  let den := 7680*s
  (num+den-1)/den-threshold k

private theorem excessTable : ∀ j : Fin 20, ∀ t : Fin 13,
    let k := j.val+1
    k*threshold k+(directRows.map (extra k (t.val+4))).sum ≤ budget k := by decide +kernel

theorem excess_budget {k h : ℕ} (k0 : 1≤k) (k1 : k≤20) (h0 : 4≤h) :
    k*threshold k+(directRows.map (extra k h)).sum ≤ budget k := by
  let t := min h 16
  have ht : t-4+4=t := by dsimp [t]; omega
  have hk : k-1+1=k := by omega
  have checked := excessTable ⟨k-1,by omega⟩ ⟨t-4,by dsimp [t]; omega⟩
  change (k-1+1)*threshold (k-1+1)+
    (directRows.map (extra (k-1+1) (t-4+4))).sum ≤ budget (k-1+1) at checked
  rw [hk,ht] at checked
  by_cases short : h≤16
  · simpa [t,min_eq_left short] using checked
  · have tags : ∀ r∈directRows, r.2.1<16 := by decide +kernel
    have same : directRows.map (extra k h)=directRows.map (extra k t) := by
      apply List.map_congr_left
      intro r hr
      have rh := tags r hr
      have x : r.2.1≠h := by omega
      have y : r.2.1≠t := by dsimp [t]; omega
      simp [extra,x,y]
    rwa [same]

def residual (k : ℕ) : ℚ :=
  let H : ℚ := 4/(2097*((k:ℚ)+3))
  let m : ℚ := (k:ℚ)+2+2097*((k:ℚ)+3)/4
  let corr := m/(m-1)
  1/2^48 + H^2 + corr*(4/3)*H^2/(1-H) +
    1/(19*m-1)+1/(991*m-1)+1/(1783*m-1) +
    corr*((price k:ℚ)/10*H+(budget k:ℚ)/100000000)

theorem numerical_gap : ∀ j : Fin 20, residual (j.val+1)+6/1000000 < 1/5100 := by
  decide +kernel

theorem infinite_tail : ∀ j : Fin 20,
    (4/3-(price (j.val+1):ℚ)/10)/80000 ≤ (threshold (j.val+1):ℚ)/100000000 := by
  decide +kernel

end E1052DirectTable

namespace E1052DirectSupport
open E1052DirectTable

private theorem ordinary_price {s k : ℕ} (lo : 2100≤ s) (hi : s≤80000) (pp : s.Prime)
    (residue : s%32=1) (ordinaryBase : s∉exceptional) (k0 : 1≤k) (k1 : k≤20)
    (large : 4*(k+2)+2097*(k+3)≤4*s) :
    100000000*(10*score s-768*price k) ≤ threshold k*7680*s := by
  have checked := ordinary hi residue
  have cop := outside_small_primes pp (by omega : 499<s)
  simp only [ordinaryRow,not_lt.mpr lo,cop,ne_eq,not_true_eq_false,ordinaryBase,
    or_self,if_false,Bool.and_eq_true,allowance,decide_eq_true_eq] at checked
  interval_cases k <;> simp [price,threshold] <;> omega

private def fees (k h s : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | r::rs => (if s=r.1 then extra k h r else 0) + fees k h s rs

private theorem fee_covers {k h : ℕ} {r : ℕ × ℕ × ℕ} {rs : List (ℕ × ℕ × ℕ)}
    (mem : r∈rs) : extra k h r ≤ fees k h r.1 rs := by
  induction rs with
  | nil => simp at mem
  | cons a rs ih =>
    rcases List.mem_cons.mp mem with eq|rest
    · subst r; simp [fees]
    · exact (ih rest).trans (Nat.le_add_left _ _)

private theorem fees_total (S : Finset ℕ) (k h : ℕ) (rs : List (ℕ × ℕ × ℕ)) :
    (∑s∈S,fees k h s rs) ≤ (rs.map (extra k h)).sum := by
  induction rs with
  | nil => simp [fees]
  | cons r rs ih =>
    simp only [fees,Finset.sum_add_distrib,List.map_cons,List.sum_cons,Finset.sum_ite_eq']
    split <;> omega

private theorem ceil_budget {num den t : ℕ} (pos : 0<den) :
    num ≤ (t+((num+den-1)/den-t))*den := by
  have r := Nat.mod_lt (num+den-1) pos
  have eq := Nat.mod_add_div (num+den-1) den
  have up : num ≤ (num+den-1)/den*den := by rw [Nat.mul_comm]; omega
  exact up.trans (Nat.mul_le_mul_right den (by omega))

private theorem scaled {s k b : ℕ} (pos : 0<s)
    (bound : 100000000*(10*score s-768*price k) ≤ b*7680*s) :
    (score s:ℚ)/(768*s) ≤ (price k:ℚ)/10/s+(b:ℚ)/100000000 := by
  have aux : 10*score s ≤ (10*score s-768*price k)+768*price k := by omega
  have natBound : 100000000*(10*score s) ≤ b*7680*s+100000000*(768*price k) := by
    calc
      _ ≤ 100000000*((10*score s-768*price k)+768*price k) := Nat.mul_le_mul_left _ aux
      _ ≤ _ := by rw [Nat.mul_add]; omega
  have rat : (100000000:ℚ)*(10*score s) ≤ b*7680*s+100000000*(768*price k) := by
    exact_mod_cast natBound
  field_simp [show (s:ℚ)≠0 by positivity]
  linarith

def unitWeight (s : ℕ) : ℚ :=
  if s≤80000 then (score s:ℚ)/(768*s) else (4/3)/(s:ℚ)

private theorem each_price {s k a h v : ℕ} (k0 : 1≤k) (k1 : k≤20) (h0 : 4≤h)
    (pp : s.Prime) (large : 4*(k+2)+2097*(k+3)≤4*s)
    (shape : a=2^h*v) (oddv : Odd v) (direct : s≤80000 → s∣2^a+1) :
    unitWeight s ≤ (price k:ℚ)/10/s+
      ((threshold k+fees k h s directRows:ℕ):ℚ)/100000000 := by
  have atOne : 4*2100≤4*s :=
    (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.add_le_add_right k0 2))
      (Nat.mul_le_mul_left 2097 (Nat.add_le_add_right k0 3))).trans large
  have lo : 2100≤ s := Nat.le_of_mul_le_mul_left atOne (by decide)
  have pos : 0<s := by omega
  by_cases small : s≤80000
  · rw [unitWeight,if_pos small]
    apply scaled pos
    by_cases mem : s∈exceptional
    · obtain ⟨split,odd⟩ := splits s mem
      obtain ⟨dv,neg⟩ := E1052DirectOrder.binary_test pp (by omega) shape oddv split
        (Nat.odd_iff.mpr odd) (direct small)
      have tag := compatible mem h0 (by omega) dv neg
      have cover := fee_covers (k:=k) (h:=h) tag
      have nc : ¬4*s<4*(k+2)+2097*(k+3) := by omega
      simp only [extra,ne_eq,not_true_eq_false,nc,or_self,if_false] at cover
      have b := ceil_budget (num:=100000000*(10*score s-768*price k))
        (t:=threshold k) (by omega : 0<7680*s)
      rw [Nat.mul_assoc]
      exact b.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left cover _))
    · obtain ⟨j,u,odd,split⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : s-1≠0)
      have dv := (E1052DirectOrder.binary_test pp (by omega) shape oddv split odd (direct small)).1
      have d32 : 32∣s-1 := (show (2:ℕ)^5∣2^(h+1) from pow_dvd_pow 2 (by omega)).trans dv
      have basic := ordinary_price lo small pp (by omega) mem k0 k1 large
      exact basic.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  · rw [unitWeight,if_neg small]
    have idx : k-1+1=k := by omega
    have tail := infinite_tail ⟨k-1,by omega⟩
    change (4/3-(price (k-1+1):ℚ)/10)/80000 ≤ (threshold (k-1+1):ℚ)/100000000 at tail
    rw [idx] at tail
    have big : (80000:ℚ) ≤ s := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge small))
    have tpos : 0 ≤ (threshold k:ℚ)/100000000 := by positivity
    have prod := mul_le_mul_of_nonneg_left big tpos
    push_cast
    field_simp [show (s:ℚ)≠0 by positivity] at *
    nlinarith [show (0:ℚ)≤(fees k h s directRows:ℚ)*s by positivity]

theorem support {a h v : ℕ} (S : Finset ℕ) (k0 : 1≤S.card) (k1 : S.card≤20)
    (h0 : 4≤h) (shape : a=2^h*v) (oddv : Odd v)
    (primes : ∀ s∈S, s.Prime)
    (large : ∀ s∈S, 4*(S.card+2)+2097*(S.card+3)≤4*s)
    (direct : ∀ s∈S, s≤80000 → s∣2^a+1) :
    (∑s∈S,unitWeight s) ≤ (price S.card:ℚ)/10*(∑s∈S,1/(s:ℚ))+
      (budget S.card:ℚ)/100000000 := by
  have point := Finset.sum_le_sum (fun s hs =>
    each_price k0 k1 h0 (primes s hs) (large s hs) shape oddv (direct s hs))
  have charge := fees_total S S.card h directRows
  have total := excess_budget k0 k1 h0
  have bound : S.card*threshold S.card+(∑s∈S,fees S.card h s directRows)≤budget S.card := by omega
  have rat : (S.card:ℚ)*threshold S.card+(∑s∈S,(fees S.card h s directRows:ℚ))≤budget S.card := by
    exact_mod_cast bound
  simp only [Nat.cast_add,Finset.sum_add_distrib,div_eq_mul_inv,←Finset.sum_mul,
    ←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,one_mul] at point ⊢
  linarith

end E1052DirectSupport

namespace E1052SmoothMass

private theorem strip_mass (G S D : Finset ℕ)
    (closed : ∀ x∈G, x.minFac∈S ∧ x/x.minFac∈D) :
    (∑x∈G,1/(x:ℚ)) ≤ (∑s∈S,1/(s:ℚ))*(∑y∈D,1/(y:ℚ)) := by
  classical
  let f (x : ℕ) := (x.minFac,x/x.minFac)
  let w (p : ℕ × ℕ) := 1/(p.1:ℚ)*(1/(p.2:ℚ))
  have recover (x : ℕ) : (f x).1*(f x).2 = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have inj : Set.InjOn f (↑G) := by
    intro x _ y _ eq
    rw [←recover x,eq,recover y]
  have image : G.image f ⊆ S ×ˢ D := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr (closed x hx)
  calc
    _ = ∑x∈G,w (f x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have eq : ((f x).1:ℚ)*(f x).2=x := by exact_mod_cast recover x
      simp only [w,one_div,←mul_inv_rev, mul_comm ((f x).2:ℚ) _,eq]
    _ = ∑p∈G.image f,w p := (Finset.sum_image inj).symm
    _ ≤ ∑p∈S ×ˢ D,w p := Finset.sum_le_sum_of_subset_of_nonneg image
      (fun p _ _ => by dsimp only [w]; positivity)
    _ = _ := by
      rw [Finset.sum_product,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun s _ => by rw [Finset.mul_sum])

/-- A finite family of composite S-smooth integers may use arbitrarily
many prime powers. The reciprocal sum is controlled by the square of the
prime reciprocal sum, independently of any individual exponent. -/
theorem composite_mass {N : ℕ} (hn : 0<N) (S G : Finset ℕ)
    (support : ∀ p, p.Prime → p∣N → p∈S)
    (members : ∀ x∈G, x∣N ∧ x≠1 ∧ ¬x.Prime)
    (small : (∑p∈S,1/(p:ℚ)) < 1) :
    (∑x∈G,1/(x:ℚ)) ≤ (∑p∈S,1/(p:ℚ))^2/(1-∑p∈S,1/(p:ℚ)) := by
  classical
  let D := N.divisors.erase 1
  let H : ℚ := ∑p∈S,1/(p:ℚ)
  let A : ℚ := ∑x∈D,1/(x:ℚ)
  have hp : 0≤H := Finset.sum_nonneg (fun p _ => by positivity)
  have hH : 0<1-H := sub_pos.mpr small
  have strip {x : ℕ} (d : x∣N) (ne : x≠1) : x.minFac∈S ∧ x/x.minFac∈N.divisors := by
    have p := Nat.minFac_prime ne
    have dv := Nat.minFac_dvd x
    refine ⟨support _ p (dv.trans d),Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩⟩
    exact (dvd_of_mul_left_dvd (a:=x.minFac) ((Nat.mul_div_cancel' dv).symm ▸ d))
  have divmass : (∑y∈N.divisors,1/(y:ℚ))=1+A := by
    have one := Nat.mem_divisors.mpr (show 1∣N ∧ N≠0 from ⟨one_dvd _,hn.ne'⟩)
    simpa [A,D,add_comm] using (Finset.sum_erase_add N.divisors (fun x : ℕ => 1/(x:ℚ)) one).symm
  have basic : A≤H*(1+A) := by
    rw [←divmass]
    apply strip_mass
    intro x hx
    exact strip (Nat.mem_divisors.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
  have factor : A ≤ H/(1-H) := (le_div_iff₀ hH).mpr (by nlinarith [basic])
  have composites : (∑x∈G,1/(x:ℚ)) ≤ H*A := by
    apply strip_mass
    intro x hx
    obtain ⟨d,ne,np⟩ := members x hx
    obtain ⟨ins,ind⟩ := strip d ne
    refine ⟨ins,Finset.mem_erase.mpr ⟨?_,ind⟩⟩
    intro eq
    have val := Nat.mul_div_cancel' (Nat.minFac_dvd x)
    rw [eq,mul_one] at val
    exact np (val ▸ Nat.minFac_prime ne)
  change _ ≤ H^2/(1-H)
  calc
    _ ≤ H*A := composites
    _ ≤ H*(H/(1-H)) := mul_le_mul_of_nonneg_left factor hp
    _ = _ := by ring


theorem smooth_composites (S G : Finset ℕ)
    (members : ∀ x∈G, 1<x ∧ ¬x.Prime ∧ ∀ p, p.Prime → p∣x → p∈S)
    (small : (∑p∈S,1/(p:ℚ)) < 1) :
    (∑x∈G,1/(x:ℚ)) ≤ (∑p∈S,1/(p:ℚ))^2/(1-∑p∈S,1/(p:ℚ)) := by
  classical
  let N := ∏x∈G,x
  have pos : 0<N := Finset.prod_pos (fun x hx => (show 0<x by have := (members x hx).1; omega))
  apply composite_mass pos S G _ _ small
  · intro p pp hd
    obtain ⟨x,hx,dx⟩ := (pp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hd
    exact (members x hx).2.2 p pp dx
  · intro x hx
    exact ⟨Finset.dvd_prod_of_mem _ hx,(members x hx).1.ne',(members x hx).2.1⟩

end E1052SmoothMass

namespace E1052ProductBudget

private theorem linear_lower (S : Finset ℕ) (f : ℕ → ℚ) (pos : ∀ p∈S, 0≤f p) :
    1+(∑p∈S,f p) ≤ ∏p∈S,(1+f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S out ih =>
    have ps : ∀ p∈S, 0≤f p := fun p hp => pos p (Finset.mem_insert_of_mem hp)
    have pa := pos a (Finset.mem_insert_self _ _)
    have s0 := Finset.sum_nonneg ps
    rw [Finset.sum_insert out,Finset.prod_insert out]
    nlinarith [ih ps, mul_nonneg pa (sub_nonneg.mpr (show 1≤∏p∈S,(1+f p) by linarith [ih ps]))]

theorem thin (S : Finset ℕ) (positive : ∀ p∈S, S.card+2<p)
    (prodBound : (∏p∈S, ((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    (∀ p∈S, 4*(S.card+2)+2097*(S.card+3)≤4*p) ∧
    (∑p∈S,1/(p:ℚ)) ≤ 4/(2097*((S.card:ℚ)+3)) := by
  classical
  let k : ℚ := S.card
  let f := fun p : ℕ => (k+3)/((p:ℚ)-2-k)
  have kp : 0≤k := by dsimp [k]; positivity
  have denom (p : ℕ) (mem : p∈S) : 0<(p:ℚ)-2-k := by
    have b : (S.card:ℚ)+2<p := by exact_mod_cast positive p mem
    dsimp [k]; linarith
  have fp (p : ℕ) (mem : p∈S) : 0≤f p := by
    exact div_nonneg (by linarith) (denom p mem).le
  have upper : 1+(∑p∈S,f p) ≤ 2101/2097 := by
    apply (linear_lower S f fp).trans
    apply le_trans (b := ∏p∈S, ((p:ℚ)+1)/((p:ℚ)-2-S.card)) _ prodBound
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro p mem
    change 1+(k+3)/((p:ℚ)-2-k)=((p:ℚ)+1)/((p:ℚ)-2-k)
    field_simp [(denom p mem).ne']
    ring
  constructor
  · intro p mem
    have b := Finset.single_le_sum fp mem
    have fb : f p ≤ 4/2097 := by linarith
    have one := (div_le_iff₀ (denom p mem)).mp fb
    have rat : 4*(k+2)+2097*(k+3)≤4*(p:ℚ) := by linarith
    dsimp [k] at rat
    exact_mod_cast rat
  · have cmp (p : ℕ) (mem : p∈S) : (k+3)*(1/(p:ℚ)) ≤ f p := by
      have den := denom p mem
      change (k+3)*(1/(p:ℚ))≤(k+3)/((p:ℚ)-2-k)
      rw [←mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left (by linarith) den (by linarith)
    have s := Finset.sum_le_sum cmp
    rw [←Finset.mul_sum] at s
    change _ ≤ 4/(2097*(k+3))
    apply (le_div_iff₀ (by positivity : 0<2097*(k+3))).mpr
    linarith

/-- The reciprocal unitary factors bound the total deficit from the fixed primes. -/
theorem deficit {ι : Type*} (R : Finset ι) (g : ι → ℚ)
    (factor : ∀ i∈R, 0≤g i ∧ g i≤1) :
    1-(∏i∈R,g i) ≤ ∑i∈R,(1-g i) := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a R out ih =>
    have fr : ∀ i∈R, 0≤g i ∧ g i≤1 := fun i hi => factor i (Finset.mem_insert_of_mem hi)
    have fa := factor a (Finset.mem_insert_self _ _)
    have up : (∏i∈R,g i) ≤ 1 := Finset.prod_le_one (fun i hi => (fr i hi).1) (fun i hi => (fr i hi).2)
    rw [Finset.prod_insert out,Finset.sum_insert out]
    nlinarith [ih fr,mul_nonneg (sub_nonneg.mpr fa.2) (sub_nonneg.mpr up)]

end E1052ProductBudget

namespace E1052RootWeights
open E1052DirectTable E1052DirectCapacity

def alive (q : ℕ) : Bool := decide (q.gcd wheel=1)
def jump (q : ℕ) : ℕ :=
  if q=16381 ∨ q=1048573 ∨ q=228223 then 38 else if q=131071 then 32 else 8

private theorem jump_eight (q : ℕ) : 8≤jump q := by
  unfold jump
  split <;> first | decide | split <;> decide

private theorem jump_four (q : ℕ) : 4≤jump q := (by decide : 4≤8).trans (jump_eight q)

def weight (q : ℕ) : ℚ := if alive q then credit alive jump 2 q else 0

theorem nonneg (q : ℕ) : 0≤weight q := by
  unfold weight
  split
  · linarith [(credit_bounds alive jump_four 2 q).1]
  · rfl

theorem bounded (q : ℕ) : weight q≤2 := by
  unfold weight
  split
  · exact (credit_bounds alive jump_four 2 q).2
  · norm_num

theorem screen (q : ℕ) : weight q ≤ (stepScore q:ℚ)/4 := by
  by_cases root : q.gcd wheel=1
  · by_cases child : (2*q-1).gcd wheel=1
    · norm_num [stepScore,root,child]; exact bounded q
    · have lo : (8:ℚ) ≤ jump q := by exact_mod_cast jump_eight q
      have rat : (2:ℚ)/(jump q:ℚ) ≤ 1/4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      simp [weight,alive,credit,stepScore,root,child]
      linarith
  · simp [weight,alive,root,stepScore]

theorem special :
    weight 8191 ≤ 1+(1+2/38)/2 ∧ weight 524287 ≤ 1+(1+2/38)/2 ∧
    weight 131071 ≤ 1+2/32 ∧ weight 228223 ≤ 1+2/38 := by decide +kernel

private theorem range_tail (n : ℕ) (f : ℕ → ℚ) (bound : ∀ i, f i≤2) :
    (∑ i∈Finset.range n, f i*(1/4:ℚ)^i) ≤ 8/3 := by
  induction n generalizing f with
  | zero => norm_num
  | succ n ih =>
    have shifted := ih (fun i => f (i+1)) (fun i => bound (i+1))
    rw [Finset.sum_range_succ']
    simp only [pow_succ,←mul_assoc,←Finset.sum_mul,pow_zero,mul_one]
    linarith [bound 0]

theorem first_three (I : Finset ℕ) (f : ℕ → ℚ) (lo : ∀ i, 0≤f i) (hi : ∀ i, f i≤2) :
    (∑i∈I,f i*(1/4:ℚ)^i) ≤ f 0+f 1/4+f 2/16+1/24 := by
  let n := I.sup id+1
  have inside : I⊆Finset.range (3+n) := by
    intro i mem
    have aux : i≤I.sup id := Finset.le_sup (f:=id) mem
    apply Finset.mem_range.mpr
    dsimp [n]; omega
  have enlarged := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => f i*(1/4:ℚ)^i)
    inside (fun i _ _ => mul_nonneg (lo i) (by positivity))
  have tail := range_tail n (fun i => f (3+i)) (fun i => hi (3+i))
  rw [Finset.sum_range_add] at enlarged
  simp only [pow_add] at enlarged
  have tail_eq : (∑i∈Finset.range n, f (3+i)*((1/4:ℚ)^3*(1/4:ℚ)^i)) =
      ((∑i∈Finset.range n,f (3+i)*(1/4:ℚ)^i))*(1/4:ℚ)^3 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [tail_eq] at enlarged
  norm_num [Finset.sum_range_succ] at enlarged
  linarith

def first (s : ℕ) : ℕ := if s%3=1 then 1 else 2
def root (s i : ℕ) : ℕ := 2^(first s+2*i)*s-1

theorem single_series (s : ℕ) (I : Finset ℕ) :
    (∑i∈I,weight (root s i)/(2:ℚ)^(first s+2*i)) ≤ (score s:ℚ)/768 := by
  have full := first_three I (fun i => weight (root s i))
    (fun i => nonneg _) (fun i => bounded _)
  have eq (i : ℕ) : weight (root s i)/(2:ℚ)^(first s+2*i) =
      weight (root s i)*(1/4:ℚ)^i/(2:ℚ)^first s := by
    rw [pow_add,pow_mul]
    norm_num
    rw [div_pow,one_pow]
    ring
  simp_rw [eq]
  rw [←Finset.sum_div]
  have a := screen (root s 0)
  have b := screen (root s 1)
  have c := screen (root s 2)
  by_cases mod : s%3=1 <;>
    norm_num [root,first,score,mod] at a b c ⊢ <;>
    norm_num [root,first,mod] at full <;> linarith


private theorem pow_mod_three (b : ℕ) : 2^b%3=if b%2=0 then 1 else 2 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    split_ifs <;> omega

theorem exponent_index {q s b : ℕ} (modq : q%3=1) (bp : 1≤b) (eq : q+1=2^b*s) :
    ∃ i, b=first s+2*i ∧ q=root s i := by
  have rem : (2^b%3)*(s%3)%3=2 := by
    rw [←Nat.mul_mod,←eq]; omega
  rw [pow_mod_three] at rem
  have indexEq : b=first s+2*((b-first s)/2) := by
    unfold first
    split_ifs at rem ⊢ <;> omega
  refine ⟨(b-first s)/2,indexEq,?_⟩
  unfold root; rw [←indexEq,←eq]; omega

theorem unscreened_series (s : ℕ) (I : Finset ℕ) :
    (∑i∈I,weight (root s i)/(2:ℚ)^(first s+2*i)) ≤ 4/3 := by
  have fin := first_three I (fun i => weight (root s i))
    (fun i => nonneg _) (fun i => bounded _)
  have eq (i : ℕ) : weight (root s i)/(2:ℚ)^(first s+2*i) =
      weight (root s i)*(1/4:ℚ)^i/(2:ℚ)^first s := by
    rw [pow_add,pow_mul]; norm_num; rw [div_pow,one_pow]; ring
  simp_rw [eq]
  rw [←Finset.sum_div]
  by_cases mod : s%3=1 <;> simp only [first,mod,if_true,if_false] <;>
    norm_num <;> linarith [bounded (root s 0),bounded (root s 1),bounded (root s 2)]

private theorem correct_root {m : ℚ} {s : ℕ} (mp : 1 < m) (ms : m≤(s:ℚ)) (i : ℕ) :
    weight (root s i)/((root s i:ℚ)-1) ≤
    m/(m-1)/s*(weight (root s i)/(2:ℚ)^(first s+2*i)) := by
  let b := first s+2*i
  have bp : 1≤b := by unfold b first; split <;> omega
  have powNat : 2≤2^b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bp
  have p2 : (2:ℚ)≤2^b := by exact_mod_cast powNat
  have sp : 0<(s:ℚ) := by linarith
  have natpos : 1≤2^b*s := Nat.mul_pos (by omega) (by exact_mod_cast (show (0:ℚ)<s from sp))
  have cast : (root s i:ℚ)=(2:ℚ)^b*s-1 := by
    unfold root; rw [Nat.cast_sub natpos]; push_cast; rfl
  have size : 2*m ≤ (2:ℚ)^b*s := (mul_le_mul_of_nonneg_left ms (by norm_num)).trans
    (mul_le_mul_of_nonneg_right p2 sp.le)
  have rp : 0<(root s i:ℚ)-1 := by linarith
  change _ ≤ m/(m-1)/s*(weight (root s i)/(2:ℚ)^b)
  have one : 1/((root s i:ℚ)-1) ≤ m/((m-1)*((2:ℚ)^b*s)) := by
    apply (div_le_div_iff₀ rp (mul_pos (by linarith) (mul_pos (by positivity) sp))).mpr
    rw [cast]
    linarith
  calc
    _ = weight (root s i)*(1/((root s i:ℚ)-1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left one (nonneg (root s i))
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem root_family {m B : ℚ} {s : ℕ} (T : Finset ℕ)
    (mp : 1 < m) (ms : m≤(s:ℚ))
    (forms : ∀ q∈T, q%3=1 ∧ ∃ b, 1≤b ∧ q+1=2^b*s)
    (series : ∀ I : Finset ℕ, (∑i∈I,weight (root s i)/(2:ℚ)^(first s+2*i)) ≤ B) :
    (∑q∈T,weight q/((q:ℚ)-1)) ≤ m/(m-1)/s*B := by
  classical
  have existsIndex (q : ℕ) (hq : q∈T) : ∃i,q=root s i := by
    obtain ⟨mod,b,bp,eq⟩ := forms q hq
    obtain ⟨i,_,rr⟩ := exponent_index mod bp eq
    exact ⟨i,rr⟩
  let index := fun q => if h : q∈T then (existsIndex q h).choose else 0
  have rootEq {q : ℕ} (hq : q∈T) : q=root s (index q) := by
    simpa only [index,dif_pos hq] using (existsIndex q hq).choose_spec
  have inj : Set.InjOn index (↑T) := fun p hp q hq eq =>
    (rootEq hp).trans ((congrArg (root s) eq).trans (rootEq hq).symm)
  have nt : 0 ≤ m/(m-1)/s := by
    apply div_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity)
  calc
    _ = ∑q∈T,weight (root s (index q))/((root s (index q):ℚ)-1) := by
      apply Finset.sum_congr rfl; intro q hq; conv_lhs => rw [rootEq hq]
    _ ≤ ∑q∈T,m/(m-1)/s*(weight (root s (index q))/(2:ℚ)^(first s+2*index q)) := by
      apply Finset.sum_le_sum; intro q _; exact correct_root mp ms _
    _ = m/(m-1)/s*(∑i∈T.image index,weight (root s i)/(2:ℚ)^(first s+2*i)) := by
      rw [Finset.sum_image inj,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (series _) nt

end E1052RootWeights

namespace E1052FixedRoots
open E1052DirectTable E1052RootWeights

def charge (q : ℕ) : ℚ := weight q/((q:ℚ)-1)
def P : ℚ := (1+(1+2/38)/2)*(1/8190+1/524286)+(1+2/32)/131070+4/(2^23-2)
def labels (flag : Bool) : Finset ℕ := if flag then
  {19,1783,7927,19*1783,19*7927,1783*7927,19*1783*7927} else
  {19,991,1783,19*991,19*1783,991*1783,19*991*1783}
def firstExponent (d : ℕ) : ℕ :=
  if d=19 then 21 else if d=991 then 11 else if d=1783 then 7 else
  if d=7927 then 19 else if d=19*1783 then 9 else if d=19*7927 then 7 else 1
def fixedPrice (d : ℕ) : ℚ :=
  let x := 2^(firstExponent d)*d
  if x=228224 then max ((1+2/38)/(228222:ℚ)) (2/(4*228224-2)) else 2/((x:ℚ)-2)
def V (flag : Bool) : ℚ := ∑d∈labels flag,fixedPrice d
def fixedSet (flag : Bool) : Finset ℕ :=
  if flag then {3,5,7,19,31,223,991,1783,7927} else {3,5,7,19,31,223,991,1783}
def L (flag : Bool) : ℚ := 1-(∏q∈fixedSet flag,(1+1/(q:ℚ)))/2

theorem fixed_gap : ∀ flag, 1/5100+P+V flag<L flag := by decide +kernel

private theorem small_table : ∀ b : Fin 23,
    let q := 2^b.val-1
    1899≤q → q.gcd wheel=1 → q=8191 ∨ q=131071 ∨ q=524287 := by decide +kernel

private theorem fixed_table : ∀ flag, ∀ d∈labels flag, ∀ b : Fin 21,
    let q := 2^b.val*d-1
    b.val%2=1 → b.val<firstExponent d → 1899≤q → (flag=true ∨ q≠7927) →
    q.gcd wheel≠1 ∨ (1367∣q ∧ 1367<q) ∨ (3343∣q ∧ 3343<q) := by decide +kernel

private theorem height {flag : Bool} {q d b : ℕ} (hd : d∈labels flag) (pp : q.Prime)
    (lo : 1899≤q) (absent : flag=true ∨ q≠7927) (odd : b%2=1) (eq : q+1=2^b*d) :
    firstExponent d≤b := by
  by_contra! short
  have top : ∀ f, ∀ t∈labels f, firstExponent t≤21 := by decide +kernel
  have bd := top flag d hd
  have row := fixed_table flag d hd ⟨b,by omega⟩
  change b%2=1 → b<firstExponent d → 1899≤2^b*d-1 → _ at row
  rw [←eq,Nat.add_sub_cancel] at row
  rcases row odd short lo absent with bad|⟨dv,lt⟩|⟨dv,lt⟩
  · exact bad (outside_small_primes pp (by omega))
  · rcases (Nat.dvd_prime pp).mp dv with x|x <;> omega
  · rcases (Nat.dvd_prime pp).mp dv with x|x <;> omega

private theorem charge_le {q : ℕ} (lo : 1<q) : charge q≤2/((q:ℚ)-1) := by
  have rat : 1<(q:ℚ) := by exact_mod_cast lo
  exact div_le_div_of_nonneg_right (bounded q) (by linarith)

theorem fixed_one {flag : Bool} {q d b : ℕ} (hd : d∈labels flag) (pp : q.Prime)
    (lo : 1899≤q) (absent : flag=true ∨ q≠7927) (odd : b%2=1) (eq : q+1=2^b*d) :
    charge q≤fixedPrice d := by
  have hb := height hd pp lo absent odd eq
  let x := 2^(firstExponent d)*d
  have xmin : ∀ f, ∀ t∈labels f, 2<2^(firstExponent t)*t := by decide +kernel
  have xnat : 2<x := xmin flag d hd
  have xp : (2:ℚ)<x := by exact_mod_cast xnat
  have qp : (1:ℚ)<q := by exact_mod_cast (by omega : 1<q)
  have ex : x≤q+1 := by rw [eq]; exact Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) hb)
  have ex' : (x:ℚ)≤(q:ℚ)+1 := by exact_mod_cast ex
  change _ ≤ if x=228224 then _ else _
  split
  next specialRoot =>
    by_cases equal : b=firstExponent d
    · have qq : q=228223 := by rw [equal] at eq; change q+1=x at eq; omega
      subst q
      exact (div_le_div_of_nonneg_right special.2.2.2 (by norm_num : (0:ℚ)≤228223-1)).trans
        (by norm_num)
    · have oddmin : ∀ f, ∀ t∈labels f, firstExponent t%2=1 := by decide +kernel
      have step : firstExponent d+2≤b := by have := oddmin flag d hd; omega
      have four : 4*x≤q+1 := calc
        _ = 2^(firstExponent d+2)*d := by simp [x,pow_add]; ring
        _ ≤ _ := eq ▸ Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) step)
      rw [specialRoot] at four
      have qr : (4*228224:ℚ)≤(q:ℚ)+1 := by exact_mod_cast four
      apply (charge_le (by omega : 1<q)).trans
      apply le_trans _ (le_max_right _ _)
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  next =>
    exact (charge_le (by omega : 1<q)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))

theorem fixed_family (flag : Bool) (Q : Finset ℕ) (label : ℕ → ℕ)
    (inj : Set.InjOn label (↑Q))
    (roots : ∀ q∈Q, label q∈labels flag ∧ q.Prime ∧ 1899≤q ∧
      (flag=true ∨ q≠7927) ∧ ∃ b, b%2=1 ∧ q+1=2^b*label q) :
    (∑q∈Q,charge q)≤V flag := by
  classical
  calc
    _ ≤ ∑q∈Q,fixedPrice (label q) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hd,pp,lo,absent,b,odd,eq⟩ := roots q hq
      exact fixed_one hd pp lo absent odd eq
    _ = ∑d∈Q.image label,fixedPrice d := (Finset.sum_image inj).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d mem; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp mem; exact (roots q hq).1
      · have prices : ∀ f, ∀ t∈labels f, 0≤fixedPrice t := by decide +kernel
        exact fun d hd _ => prices flag d hd

private theorem geometric (I : Finset ℕ) : (∑i∈I,(1/2:ℚ)^i)≤2 := by
  let n := I.sup id+1
  have sub : I⊆Finset.range n := fun i hi => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  have partialSum (j : ℕ) : (∑i∈Finset.range j,(1/2:ℚ)^i) ≤ 2 := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ,←Finset.sum_mul,pow_zero]
      linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans (partialSum n)

private theorem pure_tail (Q : Finset ℕ) (roots : ∀ q∈Q, ∃ b, 23≤b ∧ q+1=2^b) :
    (∑q∈Q,charge q) ≤ 4/(2^23-2) := by
  classical
  let i := fun q => if h : q∈Q then (roots q h).choose-23 else 0
  have rep {q : ℕ} (hq : q∈Q) : q+1=2^23*2^(i q) := by
    obtain ⟨b,eq⟩ := (roots q hq).choose_spec
    rw [←pow_add]
    simpa only [i,dif_pos hq,show 23+((roots q hq).choose-23)=(roots q hq).choose by omega] using eq
  have inj : Set.InjOn i (↑Q) := by
    intro p hp q hq hh
    have a := rep hp; have b := rep hq; rw [hh] at a; omega
  have term (q : ℕ) (mem : q∈Q) : charge q≤(2/(2^23-2))*(1/2:ℚ)^(i q) := by
    have rr : (q:ℚ)+1=2^23*(2:ℚ)^(i q) := by exact_mod_cast rep mem
    have pow : (1:ℚ)≤2^(i q) := one_le_pow₀ (by norm_num)
    have qr : (1:ℚ)<q := by linarith
    apply (charge_le (by exact_mod_cast qr)).trans
    rw [div_pow,one_pow]
    apply (div_le_iff₀ (by linarith : 0<(q:ℚ)-1)).mpr
    field_simp
    linarith
  have sum := Finset.sum_le_sum term
  rw [←Finset.mul_sum,←Finset.sum_image inj] at sum
  linarith [geometric (Q.image i)]

theorem pure_family (Q : Finset ℕ)
    (roots : ∀ q∈Q, q.Prime ∧ 1899≤q ∧ ∃ b, q+1=2^b) : (∑q∈Q,charge q) ≤ P := by
  classical
  let small : Finset ℕ := {8191,131071,524287}
  have split := Finset.sum_filter_add_sum_filter_not Q (fun q => q∈small) charge
  have early : (∑q∈Q.filter (fun q => q∈small),charge q) ≤ ∑q∈small,charge q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (fun q h => (Finset.mem_filter.mp h).2)
    intro q h _
    have lower : ∀ t∈small, 1<t := by decide +kernel
    have qr : (1:ℚ)<q := by exact_mod_cast lower q h
    exact div_nonneg (nonneg q) (by linarith)
  have rest := pure_tail (Q.filter (fun q => q∉small)) (by
    intro q h
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp h
    obtain ⟨pp,lo,b,eq⟩ := roots q mem
    refine ⟨b,?_,eq⟩
    by_contra! hb
    have test := small_table ⟨b,hb⟩
    change 1899≤2^b-1 → _ at test
    rw [←eq,Nat.add_sub_cancel] at test
    rcases test lo (outside_small_primes pp (by omega)) with e|e|e <;> subst q <;> simp [small] at out)
  have short : (∑q∈small,charge q) ≤ P-4/(2^23-2) := by decide +kernel
  linarith

end E1052FixedRoots

namespace E1052SimpleSupply
open E1052RootWeights E1052DirectCapacity E1052DirectTable

/-- The available exponent of a simple odd prime in the unitary product is one. -/
theorem unique {n r : ℕ} (T : Finset ℕ) (odd : Odd r) (once : ¬r^2∣n)
    (product : (∏q∈T,(q+1))∣2*n) {p q : ℕ} (hp : p∈T) (hq : q∈T)
    (rp : r∣p+1) (rq : r∣q+1) : p=q := by
  by_contra ne
  have two : ({p,q}:Finset ℕ)⊆T := by
    intro t ht; simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> assumption
  have take := Finset.prod_dvd_prod_of_subset _ _ (fun t : ℕ => t+1) two
  simp [ne] at take
  have copies : r^2∣(p+1)*(q+1) := by simpa [pow_two] using Nat.mul_dvd_mul rp rq
  exact once (((Nat.coprime_two_right.mpr odd).pow_left 2).dvd_of_dvd_mul_left
    (copies.trans (take.trans product)))

theorem successor {n q p : ℕ} (T : Finset ℕ) (product : (∏q∈T,(q+1))∣2*n)
    (hq : q∈T) (pp : p.Prime) (odd : 2<p) (dv : p∣q+1) : p∣n := by
  have fact := (dv.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hq)).trans product
  rcases pp.dvd_mul.mp fact with two|done
  · have := Nat.le_of_dvd (by decide : 0<2) two; omega
  · exact done

theorem sqfree_at {n q p : ℕ} (T : Finset ℕ) (product : (∏q∈T,(q+1))∣2*n)
    (hq : q∈T) (odd : Odd p) (once : ¬ p^2∣n) : ¬p^2∣q+1 := by
  intro dv
  exact once (((Nat.coprime_two_right.mpr odd).pow_left 2).dvd_of_dvd_mul_left
    ((dv.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hq)).trans product))

private theorem specialStep {r c : ℕ} (bad : c=8 ∨ c=32)
    (small : c<jump r) (jp : 8<jump r) :
    ¬(c*r-1).Prime := by
  have table : ∀ t∈([16381,1048573,228223,131071]:List ℕ), ∀ u∈([8,32]:List ℕ),
      u<jump t → 499<u*t-1 ∧ (u*t-1).gcd wheel≠1 := by decide +kernel
  have ins : r∈([16381,1048573,228223,131071]:List ℕ) := by
    unfold jump at jp; split_ifs at jp <;> simp_all <;> tauto
  obtain ⟨lo,cop⟩ := table r ins c (by simpa using bad) small
  exact fun pp => cop (outside_small_primes pp lo)

theorem step {r q : ℕ} (pr : r.Prime) (pq : q.Prime) (hr : 7<r) (hq : 7<q)
    (rm : r%3=1) (qm : q%3=1) (f5 : ¬5∣q+1) (f7 : ¬7∣q+1) (f13 : ¬13∣q+1)
    (dv : r∣q+1) : q+1=2*r ∨ jump r*r≤q+1 := by
  obtain ⟨c,eq⟩ := dv
  have ro := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have qo := Nat.odd_iff.mp (pq.odd_of_ne_two (by omega))
  have r6 : r%6=1 := by omega
  have c6 : (q+1)%6=2 := by omega
  rw [eq,Nat.mul_mod,r6,one_mul,Nat.mod_mod] at c6
  by_cases small : c<jump r
  · left
    have upper : jump r≤38 := by unfold jump; split <;> first | decide | split <;> decide
    have forbid (t : ℕ) (abs : ¬t∣q+1) : ¬t∣c := fun d => abs (eq ▸ d.trans (dvd_mul_left _ _))
    have no5 := forbid 5 f5
    have no7 := forbid 7 f7
    have no13 := forbid 13 f13
    have finite : ∀ t : Fin 38, t.val%6=2 → ¬5∣t.val → ¬7∣t.val → ¬13∣t.val →
        t.val=2 ∨ t.val=8 ∨ t.val=32 := by decide +kernel
    have cases : c=2 ∨ c=8 ∨ c=32 :=
      finite ⟨c,lt_of_lt_of_le small upper⟩ c6 no5 no7 no13
    rcases cases with e|rest
    · simpa [e,Nat.mul_comm] using eq
    · have high : 8<jump r := by rcases rest with e|e <;> omega
      have comp := specialStep rest small high
      rw [Nat.mul_comm,←eq,Nat.add_sub_cancel] at comp
      exact (comp pq).elim
  · right
    rw [eq,Nat.mul_comm r c]
    exact Nat.mul_le_mul_right _ (by omega)

theorem paths {n : ℕ} (U T : Finset ℕ) (sub : T⊆U)
    (product : (∏q∈U,(q+1))∣2*n)
    (pr : ∀ q∈T, q.Prime ∧ 499<q ∧ ¬q^2∣n)
    (filters : ∀ q∈T, q%3=1 ∧ ¬5∣q+1 ∧ ¬7∣q+1 ∧ ¬13∣q+1) :
    (∑q∈T,1/((q:ℚ)+1)) ≤
    ∑q∈T.filter (fun q => ∀r∈T, ¬r∣q+1), weight q/((q:ℚ)-1) := by
  have aliveT (q : ℕ) (hq : q∈T) : alive q=true := by
    obtain ⟨pp,lo,_⟩ := pr q hq
    simp [alive,outside_small_primes pp lo]
  have hj (q : ℕ) : 4≤jump q := by unfold jump; split <;> first | decide | split <;> decide
  apply le_trans (forest T alive jump hj 2 _ _ _) (le_of_eq ?_)
  · exact fun q hq => ⟨by have := (pr q hq).2.1; omega,aliveT q hq⟩
  · intro r hr p hp q hq rp rq
    exact unique U ((pr r hr).1.odd_of_ne_two (by have := (pr r hr).2.1; omega))
      (pr r hr).2.2 product (sub hp) (sub hq) rp rq
  · intro r hr q hq dv
    obtain ⟨rm,_,_,_⟩ := filters r hr
    obtain ⟨qm,f5,f7,f13⟩ := filters q hq
    obtain ⟨rp,rb,_⟩ := pr r hr
    obtain ⟨qp,qb,_⟩ := pr q hq
    exact step rp qp (by omega) (by omega) rm qm f5 f7 f13 dv
  · apply Finset.sum_congr rfl; intro q hq
    simp [weight,aliveT q (Finset.mem_filter.mp hq).1]

end E1052SimpleSupply

namespace E1052RootFactors
open E1052SimpleSupply E1052FixedRoots

def free (flag : Bool) : Finset ℕ :=
  if flag then {19,1783,7927} else {19,991,1783}

private theorem consumed : ∀ flag, ∀ p∈fixedSet flag, p∉free flag →
    ∃ t∈fixedSet flag,p∣t+1 := by decide +kernel

private theorem fixed_primes : ∀ flag, ∀ p∈fixedSet flag, p.Prime ∧ 2<p := by
  intro flag p mem
  cases flag <;> simp only [fixedSet,Bool.false_eq_true,if_false,if_true,
    Finset.mem_insert,Finset.mem_singleton] at mem
  · rcases mem with e|e|e|e|e|e|e|e <;> subst p <;> norm_num
  · rcases mem with e|e|e|e|e|e|e|e|e <;> subst p <;> norm_num

theorem free_info : ∀ flag, ∀ p∈free flag, p∈fixedSet flag ∧ p%3=1 := by decide +kernel

theorem filter_simple {n q : ℕ} (flag : Bool) (U : Finset ℕ)
    (once : ∀p∈U, ¬p^2∣n) (prod : (∏p∈U,(p+1))∣2*n)
    (fixed : fixedSet flag⊆U) (mem : q∈U) (out : q∉fixedSet flag) :
    ∀ p∈fixedSet flag, p∉free flag → ¬p∣q+1 := by
  intro p hp used dv
  obtain ⟨t,ht,dt⟩ := consumed flag p hp used
  have ⟨pp,gt⟩ := fixed_primes flag p hp
  have same := unique U (pp.odd_of_ne_two (by omega)) (once p (fixed hp))
    prod mem (fixed ht) dv dt
  exact out (same ▸ ht)

theorem path_filters {n q : ℕ} (flag : Bool) (U : Finset ℕ)
    (once : ∀p∈U, ¬p^2∣n) (prod : (∏p∈U,(p+1))∣2*n)
    (fixed : fixedSet flag⊆U) (mem : q∈U) (out : q∉fixedSet flag)
    (pp : q.Prime) (gt : 3<q) (no13 : ¬13∣n) :
    q%3=1 ∧ ¬5∣q+1 ∧ ¬7∣q+1 ∧ ¬13∣q+1 := by
  have all := filter_simple flag U once prod fixed mem out
  have spent (p : ℕ) (h : p=3 ∨ p=5 ∨ p=7) : ¬p∣q+1 := by
    apply all p <;> cases flag <;> rcases h with e|e|e <;> subst p <;> decide
  have f3 := spent 3 (by simp)
  have q3 : ¬3∣q := by
    intro d
    rcases (Nat.dvd_prime pp).mp d with e|e <;> omega
  exact ⟨by omega,spent 5 (by simp),spent 7 (by simp),
    fun d => no13 (successor U prod mem (by decide) (by decide) d)⟩

/-- Remove the power of two and every available fixed simple label from a root. -/
theorem decompose {n q : ℕ} (flag : Bool) (U S : Finset ℕ)
    (once : ∀p∈U, ¬p^2∣n) (prod : (∏p∈U,(p+1))∣2*n)
    (fixed : fixedSet flag⊆U) (mem : q∈U) (out : q∉fixedSet flag)
    (pp : q.Prime) (gt : 3<q) (root : ∀r∈U\fixedSet flag, ¬r∣q+1)
    (cover : ∀p, p.Prime → p∣n → p=2 ∨ p∈U ∨ p∈S) :
    ∃ b d g, 1≤b ∧ (d=1 ∨ d∈labels flag) ∧ 0<g ∧
      (∀p,p.Prime → p∣g → p∈S) ∧ q+1=2^b*d*g := by
  classical
  let x := q+1
  let P := x.primeFactors.erase 2
  let E := P.filter (fun p => p∈free flag)
  let G := P.filter (fun p => p∉free flag)
  let d := ∏p∈E,p
  let g := ∏p∈G,p^x.factorization p
  have nz : x≠0 := by dsimp [x]; omega
  have even : 2∣x := by have := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega)); dsimp [x]; omega
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,nz⟩
  have bpos := Nat.prime_two.factorization_pos_of_dvd nz even
  have ep {p : ℕ} (h : p∈E) : x.factorization p=1 := by
    obtain ⟨base,ok⟩ := Finset.mem_filter.mp h
    have prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp base).2
    have div := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp base).2
    have pos := prime.factorization_pos_of_dvd nz div
    have fr := (free_info flag p ok).1
    have notsq := sqfree_at U prod mem (prime.odd_of_ne_two (Finset.mem_erase.mp base).1)
      (once p (fixed fr))
    change ¬p^2∣x at notsq
    rw [prime.pow_dvd_iff_le_factorization nz] at notsq
    omega
  have dn : d=1 ∨ d∈labels flag := by
    have tab : ∀ f, ∀ A∈(free f).powerset, (∏p∈A,p)=1 ∨ (∏p∈A,p)∈labels f := by decide +kernel
    exact tab flag E (Finset.mem_powerset.mpr (fun p h => (Finset.mem_filter.mp h).2))
  have gp : 0<g := Finset.prod_pos fun p hp => pow_pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).pos _
  refine ⟨x.factorization 2,d,g,bpos,dn,gp,?_,?_⟩
  · intro p prime div
    obtain ⟨t,ht,powdiv⟩ := (prime.prime.dvd_finsetProd_iff (fun t => t^x.factorization t)).mp div
    have pt := prime.dvd_of_dvd_pow powdiv
    obtain ⟨htP,notfree⟩ := Finset.mem_filter.mp ht
    obtain ⟨ne,hin⟩ := Finset.mem_erase.mp htP
    have tp := Nat.prime_of_mem_primeFactors hin
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime tp).mp pt
    have pd := Nat.dvd_of_mem_primeFactors hin
    have pn := successor U prod mem prime (by have := prime.two_le; omega) pd
    rcases cover p prime pn with two|simple|done
    · contradiction
    · by_cases fr : p∈fixedSet flag
      · exact (filter_simple flag U once prod fixed mem out p fr notfree pd).elim
      · exact (root p (Finset.mem_sdiff.mpr ⟨simple,fr⟩) pd).elim
    · exact done
  · have parts := Finset.prod_filter_mul_prod_filter_not P (fun p => p∈free flag)
      (fun p => p^x.factorization p)
    change (∏p∈E,p^x.factorization p)*g=∏p∈P,p^x.factorization p at parts
    have de : (∏p∈E,p^x.factorization p)=d := Finset.prod_congr rfl (fun p h => by rw [ep h,pow_one])
    rw [de] at parts
    have whole := Finset.mul_prod_erase x.primeFactors (fun p => p^x.factorization p) two
    change 2^x.factorization 2*(∏p∈P,p^x.factorization p)=_ at whole
    rw [←parts,←Nat.prod_primeFactors_pow_factorization nz] at whole
    simpa [Nat.mul_assoc] using whole.symm

end E1052RootFactors

namespace E1052GroupedRoots
open E1052RootWeights E1052FixedRoots E1052RootFactors E1052DirectSupport E1052SimpleSupply

def pick (d : ℕ) : ℕ :=
  if 19∣d then 19 else if 991∣d then 991 else if 1783∣d then 1783 else 7927

private theorem pick_mem : ∀ f, ∀ d∈labels f, pick d∈free f ∧ pick d∣d ∧ 0<d ∧ d%3=1 := by
  decide +kernel

private theorem smooth_min {g : ℕ} {m : ℚ} (gt : 1<g) (S : Finset ℕ)
    (smooth : ∀p,p.Prime → p∣g → p∈S) (minimum : ∀p∈S,m≤(p:ℚ)) : m≤(g:ℚ) := by
  have p := Nat.minFac_prime (by omega : g≠1)
  exact (minimum _ (smooth _ p (Nat.minFac_dvd g))).trans
    (by exact_mod_cast Nat.minFac_le (by omega : 0<g))

theorem fixed_mixed {m : ℚ} {flag : Bool} {n : ℕ} (U Q S : Finset ℕ) (d g : ℕ → ℕ)
    (mp : 1 < m) (minimum : ∀p∈S,m≤(p:ℚ))
    (once : ∀p∈U, ¬p^2∣n) (prod : (∏p∈U,(p+1))∣2*n) (sub : Q⊆U)
    (fixed : fixedSet flag⊆U)
    (form : ∀q∈Q,d q∈labels flag ∧ 1<g q ∧
      (∀p,p.Prime → p∣g q → p∈S) ∧ ∃ b,1≤b ∧ q+1=2^b*d q*g q) :
    (∑q∈Q,charge q) ≤ ∑p∈free flag,1/((p:ℚ)*m-1) := by
  classical
  let j := fun q => pick (d q)
  have facts {q : ℕ} (mem : q∈Q) : j q∈free flag ∧ j q∣q+1 ∧
      2*(j q:ℚ)*m≤(q:ℚ)+1 := by
    obtain ⟨lab,gt,smooth,b,bp,eq⟩ := form q mem
    obtain ⟨fr,pd,dp,_⟩ := pick_mem flag (d q) lab
    have jp : j q≤d q := Nat.le_of_dvd dp pd
    have eq' : (q:ℚ)+1=(2:ℚ)^b*d q*g q := by exact_mod_cast eq
    have two : 2≤2^b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bp
    refine ⟨fr,eq ▸ (pd.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _),?_⟩
    rw [eq']
    exact mul_le_mul (mul_le_mul (by exact_mod_cast two) (by exact_mod_cast jp)
      (by positivity) (by positivity)) (smooth_min gt S smooth minimum) (by linarith) (by positivity)
  have jprime : ∀ f, ∀p∈free f, p.Prime ∧ 2<p := by
    intro f p mem
    cases f <;> simp [free] at mem <;> rcases mem with e|e|e <;> subst p <;> norm_num
  have inj : Set.InjOn j (↑Q) := by
    intro a ha b hb eq
    obtain ⟨pp,odd⟩ := jprime flag _ (facts ha).1
    exact unique U (pp.odd_of_ne_two (by omega)) (once _ (fixed (free_info flag _ (facts ha).1).1))
      prod (sub ha) (sub hb) (facts ha).2.1 (eq ▸ (facts hb).2.1)
  have pos (p : ℕ) (fr : p∈free flag) : 0<(p:ℚ)*m-1 := by
    have low : (2:ℚ)<p := by exact_mod_cast (jprime flag p fr).2
    nlinarith [mul_nonneg (sub_nonneg.mpr low.le) (sub_nonneg.mpr mp.le)]
  calc
    _ ≤ ∑q∈Q,1/((j q:ℚ)*m-1) := by
      apply Finset.sum_le_sum
      intro q mem
      obtain ⟨fr,_,big⟩ := facts mem
      have pi := pos _ fr
      have qr : 0<(q:ℚ)-1 := by linarith
      change weight q/((q:ℚ)-1) ≤ _
      apply (div_le_div_iff₀ qr pi).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr (bounded q)) pi.le]
    _ = ∑p∈Q.image j,1/((p:ℚ)*m-1) := by rw [Finset.sum_image inj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro p h; obtain ⟨q,mem,rfl⟩ := Finset.mem_image.mp h; exact (facts mem).1)
      (fun p mem _ => one_div_nonneg.mpr (pos p mem).le)

theorem single {m : ℚ} (S Q : Finset ℕ) (g : ℕ → ℕ)
    (mp : 1 < m) (minimum : ∀p∈S,m≤(p:ℚ))
    (form : ∀q∈Q, g q∈S ∧ q%3=1 ∧ ∃ b,1≤b ∧ q+1=2^b*g q) :
    (∑q∈Q,charge q) ≤ m/(m-1)*(∑s∈S,unitWeight s) := by
  classical
  have group := Finset.sum_fiberwise_of_maps_to (fun q mem => (form q mem).1) charge
  rw [←group,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s mem
  have shapes : ∀q∈Q.filter (fun q => g q=s), q%3=1 ∧ ∃b,1≤b ∧ q+1=2^b*s := by
    intro q h; obtain ⟨hq,eq⟩ := Finset.mem_filter.mp h; simpa [←eq] using (form q hq).2
  unfold unitWeight
  split
  · have b := root_family _ mp (minimum s mem) shapes (single_series s)
    calc _ ≤ _ := b
         _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  · have b := root_family _ mp (minimum s mem) shapes (unscreened_series s)
    calc _ ≤ _ := b
         _ = _ := by ring

theorem composite {m H : ℚ} (S Q : Finset ℕ) (g : ℕ → ℕ)
    (mp : 1 < m) (minimum : ∀p∈S,m≤(p:ℚ))
    (hs : (∑p∈S,1/(p:ℚ))≤H) (small : H<1)
    (form : ∀q∈Q, 1<g q ∧ ¬(g q).Prime ∧ (∀p,p.Prime → p∣g q → p∈S) ∧
      q%3=1 ∧ ∃ b,1≤b ∧ q+1=2^b*g q) :
    (∑q∈Q,charge q) ≤ m/(m-1)*(4/3)*H^2/(1-H) := by
  classical
  let G := Q.image g
  let A := ∑p∈S,1/(p:ℚ)
  have ap : 0≤A := Finset.sum_nonneg (fun p _ => by positivity)
  have smooth (t : ℕ) (mem : t∈G) : 1<t ∧ ¬t.Prime ∧ ∀p,p.Prime → p∣t → p∈S := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨(form q hq).1,(form q hq).2.1,(form q hq).2.2.1⟩
  have all := E1052SmoothMass.smooth_composites S G smooth (lt_of_le_of_lt hs small)
  have scaled : A^2/(1-A)≤H^2/(1-H) := by
    change A≤H at hs
    apply div_le_div₀ (by positivity) (by nlinarith [sq_nonneg (H-A)]) (by linarith) (by linarith)
  have cpos : 0 ≤ m/(m-1)*(4/3:ℚ) := by
    apply mul_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num)
  have group := Finset.sum_fiberwise_of_maps_to (s:=Q) (t:=G) (g:=g)
    (fun q h => Finset.mem_image_of_mem _ h) charge
  calc
    _ = _ := group.symm
    _ ≤ ∑t∈G,m/(m-1)*(4/3)*(1/(t:ℚ)) := by
      apply Finset.sum_le_sum
      intro t ht
      have shapes : ∀q∈Q.filter (fun q => g q=t), q%3=1 ∧ ∃b,1≤b ∧ q+1=2^b*t := by
        intro q h; obtain ⟨hq,eq⟩ := Finset.mem_filter.mp h; simpa [←eq] using (form q hq).2.2.2
      have lo := smooth_min (smooth t ht).1 S (smooth t ht).2.2 minimum
      have bound := root_family _ mp lo shapes (unscreened_series t)
      exact bound.trans_eq (by ring)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ (m/(m-1)*(4/3))*(H^2/(1-H)) := mul_le_mul_of_nonneg_left (all.trans scaled) cpos
    _ = _ := by ring

end E1052GroupedRoots

namespace E1052PathTotal
open E1052RootWeights E1052FixedRoots E1052RootFactors E1052SimpleSupply
open E1052GroupedRoots E1052DirectSupport

theorem paths_total {n : ℕ} (flag : Bool) (U S : Finset ℕ) {m H : ℚ}
    (mp : 1 < m) (minimum : ∀p∈S,m≤(p:ℚ)) (hs : (∑p∈S,1/(p:ℚ))≤H) (small : H<1)
    (prod : (∏p∈U,(p+1))∣2*n) (up : ∀p∈U,p.Prime ∧ ¬p^2∣n)
    (fixed : fixedSet flag⊆U) (large : ∀p∈U\fixedSet flag,1899≤p)
    (status : flag=true ∨ 7927∉U) (no13 : ¬13∣n)
    (cover : ∀p,p.Prime → p∣n → p=2 ∨ p∈U ∨ p∈S) :
    (∑q∈U\fixedSet flag,1/((q:ℚ)+1)) ≤
      P+V flag+(∑p∈free flag,1/((p:ℚ)*m-1))+
      m/(m-1)*(∑s∈S,unitWeight s)+m/(m-1)*(4/3)*H^2/(1-H) := by
  classical
  let T := U\fixedSet flag
  let Q := T.filter (fun q => ∀r∈T, ¬r∣q+1)
  have sub : T⊆U := Finset.sdiff_subset
  have once := fun p hp => (up p hp).2
  have ok (q : ℕ) (hq : q∈T) := path_filters flag U once prod fixed (sub hq)
    (Finset.mem_sdiff.mp hq).2 (up q (sub hq)).1 (by have := large q hq; omega) no13
  have physical : (∑q∈T,1/((q:ℚ)+1)) ≤ ∑q∈Q,charge q := paths U T sub prod
    (fun q hq => ⟨(up q (sub hq)).1,by have := large q hq; omega,(up q (sub hq)).2⟩) ok
  have all (q : ℕ) : ∃ b d g, q∈Q → 1≤b ∧ (d=1 ∨ d∈labels flag) ∧ 0<g ∧
      (∀p,p.Prime → p∣g → p∈S) ∧ q+1=2^b*d*g := by
    by_cases here : q∈Q
    · obtain ⟨t,root⟩ := Finset.mem_filter.mp here
      obtain ⟨b,d,g,val⟩ := decompose flag U S once prod fixed (sub t) (Finset.mem_sdiff.mp t).2
        (up q (sub t)).1 (by have := large q t; omega) root cover
      exact ⟨b,d,g,fun _ => val⟩
    · exact ⟨0,0,0,fun h => (here h).elim⟩
  choose b d g specs using all
  let simple := Q.filter (fun q => g q=1)
  let mixed := Q.filter (fun q => g q≠1)
  let pure := simple.filter (fun q => d q=1)
  let constant := simple.filter (fun q => d q≠1)
  let naked := mixed.filter (fun q => d q=1)
  let labelled := mixed.filter (fun q => d q≠1)
  let singles := naked.filter (fun q => (g q).Prime)
  let composites := naked.filter (fun q => ¬(g q).Prime)
  have tmem {q : ℕ} (h : q∈Q) : q∈T := (Finset.mem_filter.mp h).1
  have nonsmall {q : ℕ} (h : q∈Q) := large q (tmem h)
  have isprime {q : ℕ} (h : q∈Q) := (up q (sub (tmem h))).1
  have rmod {q : ℕ} (h : q∈Q) := (ok q (tmem h)).1
  have is794 {q : ℕ} (h : q∈Q) : flag=true ∨ q≠7927 := by
    rcases status with yes|no
    · exact Or.inl yes
    · exact Or.inr (fun eq => no (eq ▸ sub (tmem h)))
  have specPure := pure_family pure (by
    intro q h
    obtain ⟨hsimp,hd⟩ := Finset.mem_filter.mp h
    obtain ⟨hq,hg⟩ := Finset.mem_filter.mp hsimp
    exact ⟨isprime hq,nonsmall hq,b q,by simpa [hd,hg] using (specs q hq).2.2.2.2⟩)
  have fc {q : ℕ} (hc : q∈constant) : q∈Q ∧ d q∈labels flag ∧ q+1=2^(b q)*d q := by
    obtain ⟨hsimp,hd⟩ := Finset.mem_filter.mp hc
    obtain ⟨hq,hg⟩ := Finset.mem_filter.mp hsimp
    exact ⟨hq,(specs q hq).2.1.resolve_left hd,by simpa [hg] using (specs q hq).2.2.2.2⟩
  have tab : ∀ f, ∀ t∈labels f, pick t∈free f ∧ pick t∣t ∧ t%3=1 := by decide +kernel
  have memFree : ∀ f, ∀ p∈free f, Odd p := by
    intro f p h
    cases f <;> simp [free] at h <;> rcases h with e|e|e <;> subst p <;> decide
  have fixedUse {q : ℕ} (h : q∈constant) : pick (d q)∣q+1 :=
    (fc h).2.2 ▸ (tab flag _ (fc h).2.1).2.1.trans (dvd_mul_left _ _)
  have inj : Set.InjOn d (↑constant) := by
    intro p hp q hq eq
    have fr := (tab flag _ (fc hp).2.1).1
    exact unique U (memFree flag _ fr) (once _ (fixed (free_info flag _ fr).1))
      prod (sub (tmem (fc hp).1)) (sub (tmem (fc hq).1)) (fixedUse hp) (eq ▸ fixedUse hq)
  have specFixed := fixed_family flag constant d inj (by
    intro q h
    obtain ⟨hq,lab,eq⟩ := fc h
    obtain ⟨i,idx,_⟩ := exponent_index (rmod hq) (specs q hq).1 eq
    rw [first,if_pos (tab flag _ lab).2.2] at idx
    exact ⟨lab,isprime hq,nonsmall hq,is794 hq,b q,by omega,eq⟩)
  have specMixed := fixed_mixed (flag:=flag) U labelled S d g mp minimum once prod
    (fun q h => sub (tmem (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1)) fixed (by
      intro q h
      obtain ⟨hm,hd⟩ := Finset.mem_filter.mp h
      obtain ⟨hq,hg⟩ := Finset.mem_filter.mp hm
      obtain ⟨bp,lab,gp,smooth,eq⟩ := specs q hq
      exact ⟨lab.resolve_left hd,by omega,smooth,b q,bp,eq⟩)
  have nakedSpec {q : ℕ} (h : q∈naked) : q∈Q ∧ 1<g q ∧ (∀p,p.Prime → p∣g q → p∈S) ∧
      ∃e,1≤e ∧ q+1=2^e*g q := by
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp h
    obtain ⟨hq,hg⟩ := Finset.mem_filter.mp hm
    obtain ⟨bp,_,gp,smooth,eq⟩ := specs q hq
    exact ⟨hq,by omega,smooth,b q,bp,by simpa [hd] using eq⟩
  have specSingle := single S singles g mp minimum (by
    intro q h
    obtain ⟨hn,pr⟩ := Finset.mem_filter.mp h
    obtain ⟨hq,_,smooth,eq⟩ := nakedSpec hn
    exact ⟨smooth _ pr (dvd_refl _),rmod hq,eq⟩)
  have specComposite := composite S composites g mp minimum hs small (by
    intro q h
    obtain ⟨hn,pr⟩ := Finset.mem_filter.mp h
    obtain ⟨hq,gt,smooth,eq⟩ := nakedSpec hn
    exact ⟨gt,pr,smooth,rmod hq,eq⟩)
  have splitQ : (∑q∈simple,charge q)+(∑q∈mixed,charge q)=∑q∈Q,charge q :=
    Finset.sum_filter_add_sum_filter_not ..
  have splitSimple : (∑q∈pure,charge q)+(∑q∈constant,charge q)=∑q∈simple,charge q :=
    Finset.sum_filter_add_sum_filter_not ..
  have splitMixed : (∑q∈naked,charge q)+(∑q∈labelled,charge q)=∑q∈mixed,charge q :=
    Finset.sum_filter_add_sum_filter_not ..
  have splitNaked : (∑q∈singles,charge q)+(∑q∈composites,charge q)=∑q∈naked,charge q :=
    Finset.sum_filter_add_sum_filter_not ..
  change (∑q∈T,1/((q:ℚ)+1))≤_
  linarith

end E1052PathTotal

namespace E1052UnitaryDeficit

def simple (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)

theorem simple_prod {n : ℕ} (perfect : (∏p∈n.primeFactors,(p^n.factorization p+1))=2*n) :
    (∏p∈simple n,(p+1))∣2*n := by
  rw [←perfect]
  have same : (∏p∈simple n,(p+1))=∏p∈simple n,(p^n.factorization p+1) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2.2,pow_one]
  exact same ▸ Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

private theorem square_sum (S : Finset ℕ) : (∑p∈S,(1/(p:ℚ))^2)≤(∑p∈S,1/(p:ℚ))^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    rw [Finset.sum_insert out,Finset.sum_insert out]
    have pos : (0:ℚ)≤(1/(p:ℚ))*(∑t∈S,1/(t:ℚ)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
    nlinarith only [pos,ih]

private theorem reciprocal_deficit {n : ℕ} (nz : n≠0)
    (perfect : (∏p∈n.primeFactors,(p^n.factorization p+1))=2*n)
    (F : Finset ℕ) (fixed : F⊆simple n) :
    1-(∏p∈F,(1+1/(p:ℚ)))/2 ≤ ∑p∈n.primeFactors\F,1/((p:ℚ)^n.factorization p+1) := by
  classical
  let P := n.primeFactors
  let X := fun p : ℕ => (p:ℚ)^n.factorization p
  let v := fun p : ℕ => X p/(X p+1)
  have xp (p : ℕ) : 0≤X p := by dsimp [X]; positivity
  have prodX : (∏p∈P,X p)=(n:ℚ) := by
    dsimp [P,X]; exact_mod_cast (Nat.prod_primeFactors_pow_factorization nz).symm
  have plus : (∏p∈P,(X p+1))=2*(n:ℚ) := by dsimp [P,X]; exact_mod_cast perfect
  have prodv : (∏p∈P,v p)=1/2 := by
    dsimp [v]; rw [Finset.prod_div_distrib,prodX,plus]
    field_simp [show (n:ℚ)≠0 by exact_mod_cast nz]
  have sub (p : ℕ) (hp : p∈F) : p∈P := (Finset.mem_filter.mp (fixed hp)).1
  have fixedMul : (∏p∈F,(1+1/(p:ℚ)))*(∏p∈F,v p)=1 := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p h
    have pp := Nat.prime_of_mem_primeFactors (sub p h)
    have pos : 0<(p:ℚ) := by exact_mod_cast pp.pos
    dsimp [v,X]
    rw [(Finset.mem_filter.mp (fixed h)).2.2,pow_one]
    field_simp
  have comp := Finset.prod_sdiff (f:=v) (show F⊆P from fun p hp => sub p hp)
  rw [prodv] at comp
  have remain : (∏p∈P\F,v p)=(∏p∈F,(1+1/(p:ℚ)))/2 := by
    calc
      _ = ((∏p∈F,(1+1/(p:ℚ)))*(∏p∈F,v p))*(∏p∈P\F,v p) := by rw [fixedMul,one_mul]
      _ = (∏p∈F,(1+1/(p:ℚ)))*((∏p∈P\F,v p)*(∏p∈F,v p)) := by ring
      _ = _ := by rw [comp]; ring
  have val (p : ℕ) : 1-v p=1/(X p+1) := by
    have nonzero : X p+1≠0 := by linarith [xp p]
    dsimp [v]; field_simp; ring
  have deficit := E1052ProductBudget.deficit (P\F) v (by
    intro p _
    have top : 0<X p+1 := by linarith [xp p]
    exact ⟨div_nonneg (xp p) top.le,(div_le_one top).mpr (by linarith)⟩)
  rw [remain] at deficit
  simp_rw [val] at deficit
  exact deficit

theorem necessary {n : ℕ} (nz : n≠0) (perfect : (∏p∈n.primeFactors,(p^n.factorization p+1))=2*n)
    (binary : 48≤n.factorization 2) (F S : Finset ℕ) (fixed : F⊆simple n)
    (rep : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
    1-(∏p∈F,(1+1/(p:ℚ)))/2 ≤
    1/2^48+(∑p∈S,1/(p:ℚ))^2+(∑p∈simple n\F,1/((p:ℚ)+1)) := by
  classical
  let P := n.primeFactors
  let X := fun p : ℕ => (p:ℚ)^n.factorization p
  have deficit := reciprocal_deficit nz perfect F fixed
  change _ ≤ ∑p∈P\F,1/(X p+1) at deficit
  have upto (p : ℕ) (hp : p∈P\F) :
      1/(X p+1) ≤ (if p=2 then 1/(2:ℚ)^48 else 0)+
        (if p∈S then (1/(p:ℚ))^2 else 0)+
        (if p∈simple n\F then 1/((p:ℚ)+1) else 0) := by
    have ⟨mem,out⟩ := Finset.mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primeFactors mem
    have ep := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors mem)
    have pos : (0:ℚ)<p := by exact_mod_cast pr.pos
    by_cases two : p=2
    · subst p
      have lo : (2:ℚ)^48≤X 2 := by dsimp [X]; exact pow_le_pow_right₀ (by norm_num) binary
      have b : 1/(X 2+1)≤1/(2:ℚ)^48 := one_div_le_one_div_of_le (by positivity) (by linarith)
      apply b.trans
      simp only [if_true]
      apply le_trans (le_add_of_nonneg_right (by split <;> positivity)) (le_add_of_nonneg_right ?_)
      split <;> positivity
    · rw [if_neg two]
      by_cases one : n.factorization p=1
      · have single : p∈simple n\F := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem,two,one⟩,out⟩
        rw [if_pos single,show X p=(p:ℚ) by simp [X,one]]
        split_ifs <;> linarith [sq_nonneg (1/(p:ℚ))]
      · have repeated := (rep p).mpr ⟨pr,two,(pr.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩
        have pow : (p:ℚ)^2≤X p := by
          apply pow_le_pow_right₀ (by exact_mod_cast pr.one_le); omega
        have b : 1/(X p+1)≤(1/(p:ℚ))^2 := by
          rw [div_pow,one_pow]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
        rw [if_pos repeated,zero_add]
        split_ifs <;> linarith [show 0≤1/((p:ℚ)+1) by positivity]
  have s := Finset.sum_le_sum upto
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',←Finset.sum_filter] at s
  have bins : (if 2∈P\F then (1:ℚ)/2^48 else 0)≤1/2^48 := by split <;> norm_num
  have smallS : (∑p∈(P\F).filter (fun p => p∈S),(1/(p:ℚ))^2)≤∑p∈S,(1/(p:ℚ))^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p _ _ => sq_nonneg _)
  have smallU : (∑p∈(P\F).filter (fun p => p∈simple n\F),1/((p:ℚ)+1))≤
      ∑p∈simple n\F,1/((p:ℚ)+1) := Finset.sum_le_sum_of_subset_of_nonneg
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun p _ _ => by positivity)
  have sq := square_sum S
  linarith only [s,deficit,bins,smallS,smallU,sq]

end E1052UnitaryDeficit

namespace E1052DirectObstruction
open E1052FixedRoots E1052RootFactors E1052UnitaryDeficit E1052DirectTable E1052DirectSupport

private theorem labels_cost (f : Bool) {m : ℚ} (lo : 1 < m) :
    (∑p∈free f,1/((p:ℚ)*m-1)) ≤ 1/(19*m-1)+1/(991*m-1)+1/(1783*m-1) := by
  have less : 1/(7927*m-1)≤1/(991*m-1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  simp only [one_div] at less
  cases f <;> norm_num [free,Finset.sum_insert] <;> linarith

theorem nondirect {n : ℕ} (nz : n≠0) (S : Finset ℕ)
    (perfect : (∏p∈n.primeFactors,(p^n.factorization p+1))=2*n)
    (rep : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (positive : ∀p∈S,S.card+2<p)
    (thin : (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (k0 : 1≤S.card) (k1 : S.card≤20) (b48 : 48≤n.factorization 2) (d16 : 16∣n.factorization 2)
    (known : ∀p∈fixedSet false, p∣n)
    (only : ∀p,p.Prime → p∣n → p<1899 → p=2 ∨ p∈fixedSet false) :
    ∃p∈S, p≤80000 ∧ ¬p∣2^(n.factorization 2)+1 := by
  classical
  by_contra! direct
  let k := S.card
  let m : ℚ := k+2+2097*((k:ℚ)+3)/4
  let H : ℚ := 4/(2097*((k:ℚ)+3))
  let U := simple n
  let flag : Bool := decide (7927∈U)
  obtain ⟨lower,mass⟩ := E1052ProductBudget.thin S positive thin
  have kp : (0:ℚ)≤k := by positivity
  have mp : 1 < m := by dsimp [m]; linarith
  have smallH : H<1 := by
    apply (div_lt_one (by positivity : (0:ℚ)<2097*((k:ℚ)+3))).mpr; linarith
  have minimum (p : ℕ) (mem : p∈S) : m≤(p:ℚ) := by
    have rat : 4*((k:ℚ)+2)+2097*((k:ℚ)+3)≤4*p := by exact_mod_cast lower p mem
    dsimp [m]; linarith
  have twok : (1:ℚ)≤k := by exact_mod_cast k0
  have members (p : ℕ) (mem : p∈S) : 2100≤p := by
    have val := minimum p mem
    dsimp [m] at val
    exact_mod_cast (by linarith : (2100:ℚ)≤p)
  have up (p : ℕ) (h : p∈U) : p.Prime ∧ ¬p^2∣n := by
    obtain ⟨mem,_,one⟩ := Finset.mem_filter.mp h
    have pr := Nat.prime_of_mem_primeFactors mem
    exact ⟨pr,fun d => by have := (pr.pow_dvd_iff_le_factorization nz).mp d; omega⟩
  have cover (p : ℕ) (pr : p.Prime) (pn : p∣n) : p=2 ∨ p∈U ∨ p∈S := by
    by_cases two : p=2
    · exact Or.inl two
    by_cases sq : p^2∣n
    · exact Or.inr (Or.inr ((rep p).mpr ⟨pr,two,sq⟩))
    · have ep := pr.factorization_pos_of_dvd nz pn
      rw [pr.pow_dvd_iff_le_factorization nz] at sq
      exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,pn,nz⟩,two,by omega⟩))
  have fixed0 : fixedSet false⊆U := by
    intro p mem
    have elem : p.Prime ∧ p≠2 ∧ p<2100 := by
      simp [fixedSet] at mem; rcases mem with e|e|e|e|e|e|e|e <;> subst p <;> norm_num
    rcases cover p elem.1 (known p mem) with bad|good|rep'
    · exact (elem.2.1 bad).elim
    · exact good
    · exact (not_lt_of_ge (members p rep') elem.2.2).elim
  have fixed : fixedSet flag⊆U := by
    by_cases inc : 7927∈U
    · have eq : fixedSet flag=insert 7927 (fixedSet false) := by
        simp only [flag,decide_eq_true inc]; decide +kernel
      rw [eq]; exact Finset.insert_subset inc fixed0
    · simpa [flag,inc] using fixed0
  have base : fixedSet false⊆fixedSet flag := by
    have all : ∀ f, fixedSet false⊆fixedSet f := by decide +kernel
    exact all flag
  have large (p : ℕ) (mem : p∈U\fixedSet flag) : 1899≤p := by
    obtain ⟨inU,out⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨prmem,ne,_⟩ := Finset.mem_filter.mp inU
    by_contra! short
    exact out (base ((only p (up p inU).1 (Nat.dvd_of_mem_primeFactors prmem) short).resolve_left ne))
  have no13 : ¬13∣n := by
    intro dv
    have a := only 13 (by decide) dv (by decide)
    rcases a with bad|bad
    · omega
    · exact (by decide : 13∉fixedSet false) bad
  have stat : flag=true ∨ 7927∉U := by by_cases h : 7927∈U <;> simp [flag,h]
  obtain ⟨t,bt⟩ := d16
  obtain ⟨j,v,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t≠0)
  have exp : n.factorization 2=2^(j+4)*v := by rw [bt,shape,pow_add]; ring
  have priced := support S k0 k1 (h:=j+4) (by omega) exp odd (fun p h => ((rep p).mp h).1) lower direct
  have paths := E1052PathTotal.paths_total flag U S mp minimum mass smallH (simple_prod perfect)
    up fixed large stat no13 cover
  have deficit := necessary nz perfect b48 (fixedSet flag) S fixed rep
  change L flag ≤ 1/2^48+(∑p∈S,1/(p:ℚ))^2+(∑p∈U\fixedSet flag,1/((p:ℚ)+1)) at deficit
  change (∑p∈S,1/(p:ℚ))≤H at mass
  have ap : 0≤∑p∈S,1/(p:ℚ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have sq : (∑p∈S,1/(p:ℚ))^2≤H^2 := pow_le_pow_left₀ ap mass 2
  have non : (0:ℚ)≤(price k:ℚ)/10 := by positivity
  have first := mul_le_mul_of_nonneg_left mass non
  have scaled := mul_le_mul_of_nonneg_left (priced.trans (add_le_add first (le_refl ((budget k:ℚ)/100000000))))
    (show (0:ℚ) ≤ m/(m-1) by apply div_nonneg <;> linarith)
  have jval : k-1+1=k := by change S.card-1+1=S.card; omega
  have limit := numerical_gap ⟨k-1,by change S.card-1<20; omega⟩
  change residual (k-1+1)+6/1000000<1/5100 at limit
  rw [jval] at limit
  change 1/2^48+H^2+m/(m-1)*(4/3)*H^2/(1-H)+
    1/(19*m-1)+1/(991*m-1)+1/(1783*m-1)+
    m/(m-1)*((price k:ℚ)/10*H+(budget k:ℚ)/100000000)+6/1000000<1/5100 at limit
  linarith only [fixed_gap flag,labels_cost flag mp,deficit,paths,sq,scaled,limit]

end E1052DirectObstruction


private theorem anc_solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3.H1 := by
  classical
  intro r
  refine ⟨0,?_⟩
  intro n hn _ S rep positive thin _ d3 d5 d7 d19 _ d16 _ d31 only d223 d991 d1783 b48 _ k1 rmem _ direct _
  have k0 : 1≤S.card := Finset.card_pos.mpr ⟨r.val,rmem⟩
  have fact : n.factorization 2=padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have raw := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have perfect : (∏p∈n.primeFactors,(p^n.factorization p+1))=2*n := by
    simpa only [Nat.add_comm 1] using raw
  have fixed : ∀ p∈E1052FixedRoots.fixedSet false,p∣n := by
    intro p mem
    simp [E1052FixedRoots.fixedSet] at mem
    rcases mem with e|e|e|e|e|e|e|e <;> subst p <;> assumption
  have small (p : ℕ) (pr : p.Prime) (pn : p∣n) (lt : p<1899) :
      p=2 ∨ p∈E1052FixedRoots.fixedSet false := by
    simpa [E1052FixedRoots.fixedSet] using only p pr pn lt
  obtain ⟨p,hp,lo,abs⟩ := E1052DirectObstruction.nondirect hn.2.ne' S perfect rep
    (fun q h => (positive q h).2) thin k0 k1
    (by simpa only [fact] using b48) (by simpa only [fact] using d16) fixed small
  rw [fact] at abs
  exact (abs (direct p hp (lt_of_le_of_lt lo (by decide : 80000<280000)))).elim

private theorem no2048_of_16_odd {a u : ℕ} (ha : a = 16 * u) (hu : Odd u) : ¬ 2048 ∣ a := by
  obtain ⟨k, rfl⟩ := hu; omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1_H1_R1.H2 := by
  obtain ⟨A, hA⟩ := anc_solved ⟨65537, by decide⟩
  refine ⟨A, ?_⟩
  intro n c0 c1 S c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 u c22 c23 c24 _ _
  exact hA n c0 c1 S c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 (c20.trans (by decide)) c24.1 (by decide) c21 (no2048_of_16_odd c22 c23)
