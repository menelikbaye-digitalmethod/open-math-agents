import OMAStatements.S_oeis_a225131

/-
The scaled reciprocal numerator argument follows the prime-stream argument of
open-math-agents PR 51288 (for A225129 and the two other companion progressions).
The exponential bound for the primes, certified complex zero, real exclusion and
convolution limit below address Kimberling's A225131.
-/

namespace ProgressionNorm

theorem primitive_prime {p a b : ℕ} (hp : p.Prime) (hab : a.Coprime b)
    (div : p ∣ a^2+3*b^2) : p=2 ∨ p=3 ∨ p%6=1 := by
  by_cases two : p=2
  · exact Or.inl two
  by_cases three : p=3
  · exact Or.inr (Or.inl three)
  right; right
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ¬p∣2 := fun e => ((Nat.dvd_prime Nat.prime_two).mp e).elim hp.ne_one two
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  have h3 : (3 : ZMod p) ≠ 0 := by
    have h : ¬p∣3 := fun e => ((Nat.dvd_prime Nat.prime_three).mp e).elim hp.ne_one three
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 3 p).mp h
  have nzero : (a:ZMod p)^2+3*(b:ZMod p)^2=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a^2+3*b^2) p).mpr div
  have bn : (b:ZMod p)≠0 := by
    intro bz
    rw [bz] at nzero
    simp at nzero
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp nzero)
      ((ZMod.natCast_eq_zero_iff _ _).mp bz) hab
  let u : ZMod p := ((a:ZMod p)-b)/(2*b)
  have cyc : u^2+u+1=0 := by
    dsimp [u]
    field_simp
    linear_combination nzero
  have cube : u^3=1 := by linear_combination (u-1)*cyc
  have ne : u≠1 := by
    rintro he
    rw [he] at cyc
    norm_num at cyc
    exact h3 cyc
  have un : u≠0 := by rintro h; rw [h] at cube; simp at cube
  have ord : orderOf u=3 := (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one cube) |>.resolve_left (by simpa using ne)
  have d3 := ZMod.orderOf_dvd_card_sub_one un
  rw [ord] at d3
  have odd := hp.eq_two_or_odd.resolve_left two
  omega

theorem split_norm {a b : ℕ} (ha : 0<a) :
    ∃ (S : Finset ℕ) (m : ℕ), 0 < m ∧ m^2*(∏ p ∈ S,p)=a^2+3*b^2 ∧
      ∀p∈S, p.Prime ∧ (p=2 ∨ p=3 ∨ p%6=1) := by
  let g:=a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
  let x:=a/g
  let y:=b/g
  have hx : x*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hy : y*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hxy : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  have xp : 0<x := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.zero_mul] at hx
    exact ha.ne' hx.symm
  obtain ⟨q,m,hq,hm,eq,hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0<x^2+3*y^2 by positivity)
  refine ⟨q.primeFactors,m*g,Nat.mul_pos hm hg,?_,?_⟩
  · rw [Nat.prod_primeFactors_of_squarefree hs,←hx,←hy]
    linear_combination (g^2)*eq
  · intro p hp
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨prime,primitive_prime prime hxy (eq ▸ dvd_mul_of_dvd_right dvd _)⟩

end ProgressionNorm

namespace ProgressionNorm
open Finset

private def pairValue (T : ℕ) (v : ℕ × ℕ) : ℕ :=
  (3*T^2+v.1)^2+3*v.2^2

private def box (T : ℕ) := range (T^2) ×ˢ range T

private theorem box_bounds {T : ℕ} {v : ℕ × ℕ} (hv : v ∈ box T) :
    (3*T^2+v.1)^2≤pairValue T v ∧ pairValue T v<(3*T^2+v.1+1)^2 ∧
    pairValue T v≤(5*T^2)^2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp hv
  have a:=mem_range.mp ha
  have b:=mem_range.mp hb
  have bs:=Nat.pow_le_pow_left (Nat.le_of_lt b) 2
  have x : 3*T^2+v.1+1≤5*T^2 := by omega
  have next:=Nat.pow_le_pow_left x 2
  unfold pairValue
  refine ⟨Nat.le_add_right _ _,?_,?_⟩
  · nlinarith
  · nlinarith

private theorem box_inj (T : ℕ) : Set.InjOn (pairValue T) (box T) := by
  intro v hv w hw he
  have a := box_bounds hv
  have b := box_bounds hw
  have eq : v.1=w.1 := by
    rcases lt_trichotomy v.1 w.1 with lt|eq|gt
    · have z := Nat.pow_le_pow_left (show 3*T^2+v.1+1 ≤ 3*T^2+w.1 by omega) 2
      omega
    · exact eq
    · have z := Nat.pow_le_pow_left (show 3*T^2+w.1+1 ≤ 3*T^2+v.1 by omega) 2
      omega
  apply Prod.ext eq
  dsimp [pairValue] at he
  rw [eq] at he
  have := Nat.add_left_cancel he
  nlinarith

private def weight (S : Finset ℕ) := ∏ p ∈ S, p.sqrt

private def buckets (P : Finset ℕ) (A : ℕ) :=
  P.powerset.sigma fun S => Icc 1 (A/weight S)

private def decode (u : Σ _ : Finset ℕ, ℕ) : ℕ := u.2^2*∏ p ∈ u.1,p

private theorem weight_pos {S : Finset ℕ} (h : ∀p∈S, Nat.Prime p) : 0<weight S := by
  exact Finset.prod_pos (fun p hp => Nat.sqrt_pos.mpr (h p hp).pos)

private theorem weight_sq (S : Finset ℕ) : weight S ^ 2 ≤ ∏ p ∈ S,p := by
  unfold weight
  rw [←Finset.prod_pow]
  exact Finset.prod_le_prod' (fun p _ => Nat.sqrt_le' p)

private theorem inject_range {T : ℕ} (pos : 0<T) {P : Finset ℕ}
    (covers : ∀p, Nat.Prime p → (p=2 ∨ p=3 ∨ p%6=1) → p≤(5*T^2)^2 → p∈P) :
    (box T).image (pairValue T) ⊆ (buckets P (5*T^2)).image decode := by
  intro n hn
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
  have bx:=box_bounds hv
  have va : 0<3*T^2+v.1 := by positivity
  obtain ⟨S,m,hm,e,hS⟩ := split_norm (b:=v.2) va
  change m^2*(∏p∈S,p)=pairValue T v at e
  have ss : S⊆P := by
    intro p hp
    obtain ⟨hpr,hr⟩:=hS p hp
    apply covers p hpr hr
    have d : p∣pairValue T v := e ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _
    exact (Nat.le_of_dvd (bx.1.trans_lt' (by positivity)) d).trans bx.2.2
  have hs := weight_pos (fun p hp => (hS p hp).1)
  have bound : m*weight S≤5*T^2 := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (n:=2) (by decide)).mp
    rw [Nat.mul_pow]
    exact (Nat.mul_le_mul_left _ (weight_sq S)).trans (e.le.trans bx.2.2)
  refine mem_image.mpr ⟨⟨S,m⟩,?_,e⟩
  exact mem_sigma.mpr ⟨mem_powerset.mpr ss,mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le hs).mpr bound⟩⟩

private theorem buckets_bound (P : Finset ℕ) (A : ℕ) :
    ((buckets P A).card : ℚ) ≤ A*∏ p∈P,(1+1/(p.sqrt:ℚ)) := by
  rw [Finset.prod_one_add,Finset.mul_sum]
  unfold buckets
  rw [Finset.card_sigma,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro S _
  simp only [Nat.card_Icc,Nat.add_sub_cancel]
  have h : ((A / weight S : ℕ) : ℚ)≤(A:ℚ)/(weight S:ℚ) := Nat.cast_div_le
  calc
    _ ≤ (A:ℚ)/(weight S:ℚ) := by simpa using h
    _ = _ := by simp [weight,div_eq_mul_inv]

theorem count_primes {T : ℕ} (pos : 0<T) {P : Finset ℕ}
    (covers : ∀p, Nat.Prime p → (p=2 ∨ p=3 ∨ p%6=1) → p≤(5*T^2)^2 → p∈P) :
    (T:ℚ)≤5*∏ p∈P,(1+1/(p.sqrt:ℚ)) := by
  have a := Finset.card_le_card (inject_range pos covers)
  rw [Finset.card_image_of_injOn (box_inj T)] at a
  have b:=a.trans (Finset.card_image_le)
  have h : ((T^2*T:ℕ):ℚ)≤((buckets P (5*T^2)).card:ℚ) := by
    exact_mod_cast (by simpa [box] using b : T^2*T≤(buckets P (5*T^2)).card)
  have scale := h.trans (buckets_bound P (5*T^2))
  push_cast at scale
  have ht : 0<(T:ℚ)^2 := by positivity
  nlinarith only [scale,ht]

end ProgressionNorm

namespace ProgressionNorm
open Finset

def factor (a : ℕ) : ℚ := 1+1/(a.sqrt:ℚ)

private theorem factor_one (a : ℕ) : 1 ≤ factor a := by unfold factor; linarith [show 0≤1/(a.sqrt:ℚ) by positivity]

private theorem factor_anti {a b : ℕ} (ha : 0 < a) (hab : a≤b) :
    factor b ≤ factor a := by
  unfold factor
  gcongr

private def pre (n:ℕ) : ℚ := 4*∏ i ∈ range n, factor (6*i+7)
private theorem pre_succ (n:ℕ) : pre (n+1) = pre n*factor (6*n+7) := by simp [pre,Finset.prod_range_succ,mul_assoc]
private theorem pr0 : pre 0=4 := by simp [pre]
private theorem pr1 : pre 1=(6:ℚ)/1 := by
  rw [show 1=0+1 by decide,pre_succ,pr0]; norm_num [factor]
private theorem pr2 : pre 2=(8:ℚ)/1 := by
  rw [show 2=1+1 by decide,pre_succ,pr1]; norm_num [factor]
private theorem pr3 : pre 3=(10:ℚ)/1 := by
  rw [show 3=2+1 by decide,pre_succ,pr2]; norm_num [factor]
private theorem pr4 : pre 4=(12:ℚ)/1 := by
  rw [show 4=3+1 by decide,pre_succ,pr3]; norm_num [factor]
private theorem pr5 : pre 5=(72:ℚ)/5 := by
  rw [show 5=4+1 by decide,pre_succ,pr4]; norm_num [factor]
private theorem pr6 : pre 6=(84:ℚ)/5 := by
  rw [show 6=5+1 by decide,pre_succ,pr5]; norm_num [factor]
private theorem pr7 : pre 7=(98:ℚ)/5 := by
  rw [show 7=6+1 by decide,pre_succ,pr6]; norm_num [factor]
private theorem pr8 : pre 8=(112:ℚ)/5 := by
  rw [show 8=7+1 by decide,pre_succ,pr7]; norm_num [factor]
private theorem pr9 : pre 9=(128:ℚ)/5 := by
  rw [show 9=8+1 by decide,pre_succ,pr8]; norm_num [factor]
private theorem pr10 : pre 10=(1024:ℚ)/35 := by
  rw [show 10=9+1 by decide,pre_succ,pr9]; norm_num [factor]
private theorem pr11 : pre 11=(1152:ℚ)/35 := by
  rw [show 11=10+1 by decide,pre_succ,pr10]; norm_num [factor]
private theorem pr12 : pre 12=(1296:ℚ)/35 := by
  rw [show 12=11+1 by decide,pre_succ,pr11]; norm_num [factor]
private theorem pr13 : pre 13=(1458:ℚ)/35 := by
  rw [show 13=12+1 by decide,pre_succ,pr12]; norm_num [factor]
private theorem pr14 : pre 14=(324:ℚ)/7 := by
  rw [show 14=13+1 by decide,pre_succ,pr13]; norm_num [factor]
private theorem pr15 : pre 15=(360:ℚ)/7 := by
  rw [show 15=14+1 by decide,pre_succ,pr14]; norm_num [factor]
private theorem pr16 : pre 16=(400:ℚ)/7 := by
  rw [show 16=15+1 by decide,pre_succ,pr15]; norm_num [factor]
private theorem pr17 : pre 17=(440:ℚ)/7 := by
  rw [show 17=16+1 by decide,pre_succ,pr16]; norm_num [factor]
private theorem pr18 : pre 18=(484:ℚ)/7 := by
  rw [show 18=17+1 by decide,pre_succ,pr17]; norm_num [factor]
private theorem pr19 : pre 19=(2662:ℚ)/35 := by
  rw [show 19=18+1 by decide,pre_succ,pr18]; norm_num [factor]
private theorem pr20 : pre 20=(2904:ℚ)/35 := by
  rw [show 20=19+1 by decide,pre_succ,pr19]; norm_num [factor]
private theorem pr21 : pre 21=(3168:ℚ)/35 := by
  rw [show 21=20+1 by decide,pre_succ,pr20]; norm_num [factor]
private theorem pr22 : pre 22=(3456:ℚ)/35 := by
  rw [show 22=21+1 by decide,pre_succ,pr21]; norm_num [factor]
private theorem pr23 : pre 23=(41472:ℚ)/385 := by
  rw [show 23=22+1 by decide,pre_succ,pr22]; norm_num [factor]
private theorem pr24 : pre 24=(44928:ℚ)/385 := by
  rw [show 24=23+1 by decide,pre_succ,pr23]; norm_num [factor]
private theorem pr25 : pre 25=(48672:ℚ)/385 := by
  rw [show 25=24+1 by decide,pre_succ,pr24]; norm_num [factor]
private theorem pr26 : pre 26=(52728:ℚ)/385 := by
  rw [show 26=25+1 by decide,pre_succ,pr25]; norm_num [factor]
private theorem pr27 : pre 27=(57122:ℚ)/385 := by
  rw [show 27=26+1 by decide,pre_succ,pr26]; norm_num [factor]
private theorem pr28 : pre 28=(8788:ℚ)/55 := by
  rw [show 28=27+1 by decide,pre_succ,pr27]; norm_num [factor]
private theorem pr29 : pre 29=(9464:ℚ)/55 := by
  rw [show 29=28+1 by decide,pre_succ,pr28]; norm_num [factor]
private theorem pr30 : pre 30=(10192:ℚ)/55 := by
  rw [show 30=29+1 by decide,pre_succ,pr29]; norm_num [factor]
private theorem pr31 : pre 31=(10976:ℚ)/55 := by
  rw [show 31=30+1 by decide,pre_succ,pr30]; norm_num [factor]
private theorem pr32 : pre 32=(153664:ℚ)/715 := by
  rw [show 32=31+1 by decide,pre_succ,pr31]; norm_num [factor]
private theorem pr33 : pre 33=(32928:ℚ)/143 := by
  rw [show 33=32+1 by decide,pre_succ,pr32]; norm_num [factor]
private theorem pr34 : pre 34=(35280:ℚ)/143 := by
  rw [show 34=33+1 by decide,pre_succ,pr33]; norm_num [factor]
private theorem pr35 : pre 35=(37800:ℚ)/143 := by
  rw [show 35=34+1 by decide,pre_succ,pr34]; norm_num [factor]
private theorem pr36 : pre 36=(40500:ℚ)/143 := by
  rw [show 36=35+1 by decide,pre_succ,pr35]; norm_num [factor]
private theorem pr37 : pre 37=(303750:ℚ)/1001 := by
  rw [show 37=36+1 by decide,pre_succ,pr36]; norm_num [factor]
private theorem pr38 : pre 38=(324000:ℚ)/1001 := by
  rw [show 38=37+1 by decide,pre_succ,pr37]; norm_num [factor]
private theorem pr39 : pre 39=(345600:ℚ)/1001 := by
  rw [show 39=38+1 by decide,pre_succ,pr38]; norm_num [factor]
private theorem pr40 : pre 40=(368640:ℚ)/1001 := by
  rw [show 40=39+1 by decide,pre_succ,pr39]; norm_num [factor]
private theorem pr41 : pre 41=(393216:ℚ)/1001 := by
  rw [show 41=40+1 by decide,pre_succ,pr40]; norm_num [factor]
private theorem pr42 : pre 42=(2097152:ℚ)/5005 := by
  rw [show 42=41+1 by decide,pre_succ,pr41]; norm_num [factor]
private theorem pr43 : pre 43=(2228224:ℚ)/5005 := by
  rw [show 43=42+1 by decide,pre_succ,pr42]; norm_num [factor]
private theorem pr44 : pre 44=(2367488:ℚ)/5005 := by
  rw [show 44=43+1 by decide,pre_succ,pr43]; norm_num [factor]
private theorem pr45 : pre 45=(2515456:ℚ)/5005 := by
  rw [show 45=44+1 by decide,pre_succ,pr44]; norm_num [factor]
private theorem pr46 : pre 46=(2672672:ℚ)/5005 := by
  rw [show 46=45+1 by decide,pre_succ,pr45]; norm_num [factor]
private theorem pr47 : pre 47=(2839714:ℚ)/5005 := by
  rw [show 47=46+1 by decide,pre_succ,pr46]; norm_num [factor]
private theorem pr48 : pre 48=(3006756:ℚ)/5005 := by
  rw [show 48=47+1 by decide,pre_succ,pr47]; norm_num [factor]
private theorem pr49 : pre 49=(3183624:ℚ)/5005 := by
  rw [show 49=48+1 by decide,pre_succ,pr48]; norm_num [factor]
private theorem pr50 : pre 50=(3370896:ℚ)/5005 := by
  rw [show 50=49+1 by decide,pre_succ,pr49]; norm_num [factor]
private theorem pr51 : pre 51=(3569184:ℚ)/5005 := by
  rw [show 51=50+1 by decide,pre_succ,pr50]; norm_num [factor]
private theorem pr52 : pre 52=(3779136:ℚ)/5005 := by
  rw [show 52=51+1 by decide,pre_succ,pr51]; norm_num [factor]
private theorem pr53 : pre 53=(68024448:ℚ)/85085 := by
  rw [show 53=52+1 by decide,pre_succ,pr52]; norm_num [factor]
private theorem pr54 : pre 54=(71803584:ℚ)/85085 := by
  rw [show 54=53+1 by decide,pre_succ,pr53]; norm_num [factor]
private theorem pr55 : pre 55=(75792672:ℚ)/85085 := by
  rw [show 55=54+1 by decide,pre_succ,pr54]; norm_num [factor]
private theorem pr56 : pre 56=(80003376:ℚ)/85085 := by
  rw [show 56=55+1 by decide,pre_succ,pr55]; norm_num [factor]
private theorem pr57 : pre 57=(84448008:ℚ)/85085 := by
  rw [show 57=56+1 by decide,pre_succ,pr56]; norm_num [factor]
private theorem pr58 : pre 58=(89139564:ℚ)/85085 := by
  rw [show 58=57+1 by decide,pre_succ,pr57]; norm_num [factor]
private theorem pr59 : pre 59=(94091762:ℚ)/85085 := by
  rw [show 59=58+1 by decide,pre_succ,pr58]; norm_num [factor]
private theorem pr60 : pre 60=(19808792:ℚ)/17017 := by
  rw [show 60=59+1 by decide,pre_succ,pr59]; norm_num [factor]
private theorem pr61 : pre 61=(20851360:ℚ)/17017 := by
  rw [show 61=60+1 by decide,pre_succ,pr60]; norm_num [factor]
private theorem pr62 : pre 62=(21948800:ℚ)/17017 := by
  rw [show 62=61+1 by decide,pre_succ,pr61]; norm_num [factor]
private theorem pr63 : pre 63=(23104000:ℚ)/17017 := by
  rw [show 63=62+1 by decide,pre_succ,pr62]; norm_num [factor]
private theorem pr64 : pre 64=(24320000:ℚ)/17017 := by
  rw [show 64=63+1 by decide,pre_succ,pr63]; norm_num [factor]
private theorem pr65 : pre 65=(25600000:ℚ)/17017 := by
  rw [show 65=64+1 by decide,pre_succ,pr64]; norm_num [factor]
private theorem pr66 : pre 66=(512000000:ℚ)/323323 := by
  rw [show 66=65+1 by decide,pre_succ,pr65]; norm_num [factor]
private theorem pr67 : pre 67=(76800000:ℚ)/46189 := by
  rw [show 67=66+1 by decide,pre_succ,pr66]; norm_num [factor]
private theorem pr68 : pre 68=(80640000:ℚ)/46189 := by
  rw [show 68=67+1 by decide,pre_succ,pr67]; norm_num [factor]
private theorem pr69 : pre 69=(84672000:ℚ)/46189 := by
  rw [show 69=68+1 by decide,pre_succ,pr68]; norm_num [factor]
private theorem pr70 : pre 70=(88905600:ℚ)/46189 := by
  rw [show 70=69+1 by decide,pre_succ,pr69]; norm_num [factor]
private theorem pr71 : pre 71=(93350880:ℚ)/46189 := by
  rw [show 71=70+1 by decide,pre_succ,pr70]; norm_num [factor]
private theorem pr72 : pre 72=(98018424:ℚ)/46189 := by
  rw [show 72=71+1 by decide,pre_succ,pr71]; norm_num [factor]
private theorem pr73 : pre 73=(514596726:ℚ)/230945 := by
  rw [show 73=72+1 by decide,pre_succ,pr72]; norm_num [factor]
private theorem pr74 : pre 74=(49009212:ℚ)/20995 := by
  rw [show 74=73+1 by decide,pre_succ,pr73]; norm_num [factor]
private theorem pr75 : pre 75=(51342984:ℚ)/20995 := by
  rw [show 75=74+1 by decide,pre_succ,pr74]; norm_num [factor]
private theorem pr76 : pre 76=(53787888:ℚ)/20995 := by
  rw [show 76=75+1 by decide,pre_succ,pr75]; norm_num [factor]
private theorem pr77 : pre 77=(56349216:ℚ)/20995 := by
  rw [show 77=76+1 by decide,pre_succ,pr76]; norm_num [factor]
private theorem pr78 : pre 78=(59032512:ℚ)/20995 := by
  rw [show 78=77+1 by decide,pre_succ,pr77]; norm_num [factor]
private theorem pr79 : pre 79=(61843584:ℚ)/20995 := by
  rw [show 79=78+1 by decide,pre_succ,pr78]; norm_num [factor]
private theorem pr80 : pre 80=(453519616:ℚ)/146965 := by
  rw [show 80=79+1 by decide,pre_succ,pr79]; norm_num [factor]
private theorem pr81 : pre 81=(474134144:ℚ)/146965 := by
  rw [show 81=80+1 by decide,pre_succ,pr80]; norm_num [factor]
private theorem pr82 : pre 82=(495685696:ℚ)/146965 := by
  rw [show 82=81+1 by decide,pre_succ,pr81]; norm_num [factor]
private theorem pr83 : pre 83=(518216864:ℚ)/146965 := by
  rw [show 83=82+1 by decide,pre_succ,pr82]; norm_num [factor]
private theorem pr84 : pre 84=(541772176:ℚ)/146965 := by
  rw [show 84=83+1 by decide,pre_succ,pr83]; norm_num [factor]
private theorem pr85 : pre 85=(566398184:ℚ)/146965 := by
  rw [show 85=84+1 by decide,pre_succ,pr84]; norm_num [factor]
private theorem pr86 : pre 86=(592143556:ℚ)/146965 := by
  rw [show 86=85+1 by decide,pre_succ,pr85]; norm_num [factor]
private theorem pr87 : pre 87=(6809650894:ℚ)/1616615 := by
  rw [show 87=86+1 by decide,pre_succ,pr86]; norm_num [factor]
private theorem pr88 : pre 88=(7105722672:ℚ)/1616615 := by
  rw [show 88=87+1 by decide,pre_succ,pr87]; norm_num [factor]
private theorem pr89 : pre 89=(7414667136:ℚ)/1616615 := by
  rw [show 89=88+1 by decide,pre_succ,pr88]; norm_num [factor]
private theorem pr90 : pre 90=(7737043968:ℚ)/1616615 := by
  rw [show 90=89+1 by decide,pre_succ,pr89]; norm_num [factor]
private theorem pr91 : pre 91=(8073437184:ℚ)/1616615 := by
  rw [show 91=90+1 by decide,pre_succ,pr90]; norm_num [factor]
private theorem pr92 : pre 92=(8424456192:ℚ)/1616615 := by
  rw [show 92=91+1 by decide,pre_succ,pr91]; norm_num [factor]
private theorem pr93 : pre 93=(8790736896:ℚ)/1616615 := by
  rw [show 93=92+1 by decide,pre_succ,pr92]; norm_num [factor]
private theorem pr94 : pre 94=(9172942848:ℚ)/1616615 := by
  rw [show 94=93+1 by decide,pre_succ,pr93]; norm_num [factor]
private theorem pr95 : pre 95=(220150628352:ℚ)/37182145 := by
  rw [show 95=94+1 by decide,pre_succ,pr94]; norm_num [factor]
private theorem pr96 : pre 96=(45864714240:ℚ)/7436429 := by
  rw [show 96=95+1 by decide,pre_succ,pr95]; norm_num [factor]
private theorem pr97 : pre 97=(47775744000:ℚ)/7436429 := by
  rw [show 97=96+1 by decide,pre_succ,pr96]; norm_num [factor]
private theorem pr98 : pre 98=(49766400000:ℚ)/7436429 := by
  rw [show 98=97+1 by decide,pre_succ,pr97]; norm_num [factor]
private theorem pr99 : pre 99=(51840000000:ℚ)/7436429 := by
  rw [show 99=98+1 by decide,pre_succ,pr98]; norm_num [factor]
private theorem pr100 : pre 100=(54000000000:ℚ)/7436429 := by
  rw [show 100=99+1 by decide,pre_succ,pr99]; norm_num [factor]
private theorem pr101 : pre 101=(56250000000:ℚ)/7436429 := by
  rw [show 101=100+1 by decide,pre_succ,pr100]; norm_num [factor]
private theorem pr102 : pre 102=(58593750000:ℚ)/7436429 := by
  rw [show 102=101+1 by decide,pre_succ,pr101]; norm_num [factor]
private theorem pr103 : pre 103=(61035156250:ℚ)/7436429 := by
  rw [show 103=102+1 by decide,pre_succ,pr102]; norm_num [factor]
private theorem pr104 : pre 104=(4882812500:ℚ)/572033 := by
  rw [show 104=103+1 by decide,pre_succ,pr103]; norm_num [factor]
private theorem pr105 : pre 105=(5078125000:ℚ)/572033 := by
  rw [show 105=104+1 by decide,pre_succ,pr104]; norm_num [factor]
private theorem pr106 : pre 106=(5281250000:ℚ)/572033 := by
  rw [show 106=105+1 by decide,pre_succ,pr105]; norm_num [factor]
private theorem pr107 : pre 107=(5492500000:ℚ)/572033 := by
  rw [show 107=106+1 by decide,pre_succ,pr106]; norm_num [factor]
private theorem pr108 : pre 108=(5712200000:ℚ)/572033 := by
  rw [show 108=107+1 by decide,pre_succ,pr107]; norm_num [factor]
private theorem pr109 : pre 109=(5940688000:ℚ)/572033 := by
  rw [show 109=108+1 by decide,pre_succ,pr108]; norm_num [factor]
private theorem pr110 : pre 110=(6178315520:ℚ)/572033 := by
  rw [show 110=109+1 by decide,pre_succ,pr109]; norm_num [factor]
private theorem pr111 : pre 111=(32127240704:ℚ)/2860165 := by
  rw [show 111=110+1 by decide,pre_succ,pr110]; norm_num [factor]
private theorem pr112 : pre 112=(835308258304:ℚ)/71504125 := by
  rw [show 112=111+1 by decide,pre_succ,pr111]; norm_num [factor]
private theorem pr113 : pre 113=(867435499008:ℚ)/71504125 := by
  rw [show 113=112+1 by decide,pre_succ,pr112]; norm_num [factor]
private theorem pr114 : pre 114=(900798402816:ℚ)/71504125 := by
  rw [show 114=113+1 by decide,pre_succ,pr113]; norm_num [factor]
private theorem pr115 : pre 115=(935444495232:ℚ)/71504125 := by
  rw [show 115=114+1 by decide,pre_succ,pr114]; norm_num [factor]
private theorem pr116 : pre 116=(971423129664:ℚ)/71504125 := by
  rw [show 116=115+1 by decide,pre_succ,pr115]; norm_num [factor]
private theorem pr117 : pre 117=(1008785557728:ℚ)/71504125 := by
  rw [show 117=116+1 by decide,pre_succ,pr116]; norm_num [factor]
private theorem pr118 : pre 118=(1047585002256:ℚ)/71504125 := by
  rw [show 118=117+1 by decide,pre_succ,pr117]; norm_num [factor]
private theorem pr119 : pre 119=(1087876733112:ℚ)/71504125 := by
  rw [show 119=118+1 by decide,pre_succ,pr118]; norm_num [factor]
private theorem pr120 : pre 120=(1129718145924:ℚ)/71504125 := by
  rw [show 120=119+1 by decide,pre_succ,pr119]; norm_num [factor]
private theorem pr121 : pre 121=(15251194969974:ℚ)/929553625 := by
  rw [show 121=120+1 by decide,pre_succ,pr120]; norm_num [factor]
private theorem pr122 : pre 122=(2259436291848:ℚ)/132793375 := by
  rw [show 122=121+1 by decide,pre_succ,pr121]; norm_num [factor]
private theorem pr123 : pre 123=(2343119117472:ℚ)/132793375 := by
  rw [show 123=122+1 by decide,pre_succ,pr122]; norm_num [factor]
private theorem pr124 : pre 124=(2429901307008:ℚ)/132793375 := by
  rw [show 124=123+1 by decide,pre_succ,pr123]; norm_num [factor]
private theorem pr125 : pre 125=(2519897651712:ℚ)/132793375 := by
  rw [show 125=124+1 by decide,pre_succ,pr124]; norm_num [factor]
private theorem pr126 : pre 126=(2613227194368:ℚ)/132793375 := by
  rw [show 126=125+1 by decide,pre_succ,pr125]; norm_num [factor]
private theorem pr127 : pre 127=(2710013386752:ℚ)/132793375 := by
  rw [show 127=126+1 by decide,pre_succ,pr126]; norm_num [factor]
private theorem pr128 : pre 128=(2810384252928:ℚ)/132793375 := by
  rw [show 128=127+1 by decide,pre_succ,pr127]; norm_num [factor]
private theorem pr129 : pre 129=(2914472558592:ℚ)/132793375 := by
  rw [show 129=128+1 by decide,pre_succ,pr128]; norm_num [factor]
private theorem pr130 : pre 130=(3022415986688:ℚ)/132793375 := by
  rw [show 130=129+1 by decide,pre_succ,pr129]; norm_num [factor]
private theorem pr131 : pre 131=(3130359414784:ℚ)/132793375 := by
  rw [show 131=130+1 by decide,pre_succ,pr130]; norm_num [factor]
private theorem pr132 : pre 132=(3242157965312:ℚ)/132793375 := by
  rw [show 132=131+1 by decide,pre_succ,pr131]; norm_num [factor]
private theorem pr133 : pre 133=(3357949321216:ℚ)/132793375 := by
  rw [show 133=132+1 by decide,pre_succ,pr132]; norm_num [factor]
private theorem pr134 : pre 134=(3477876082688:ℚ)/132793375 := by
  rw [show 134=133+1 by decide,pre_succ,pr133]; norm_num [factor]
private theorem pr135 : pre 135=(3602085942784:ℚ)/132793375 := by
  rw [show 135=134+1 by decide,pre_succ,pr134]; norm_num [factor]
private theorem pr136 : pre 136=(3730731869312:ℚ)/132793375 := by
  rw [show 136=135+1 by decide,pre_succ,pr135]; norm_num [factor]
private theorem pr137 : pre 137=(3863972293216:ℚ)/132793375 := by
  rw [show 137=136+1 by decide,pre_succ,pr136]; norm_num [factor]
private theorem pr138 : pre 138=(4001971303688:ℚ)/132793375 := by
  rw [show 138=137+1 by decide,pre_succ,pr137]; norm_num [factor]
private theorem pr139 : pre 139=(29014291951738:ℚ)/929553625 := by
  rw [show 139=138+1 by decide,pre_succ,pr138]; norm_num [factor]
private theorem pr140 : pre 140=(6002956955532:ℚ)/185910725 := by
  rw [show 140=139+1 by decide,pre_succ,pr139]; norm_num [factor]
private theorem pr141 : pre 141=(1241991094248:ℚ)/37182145 := by
  rw [show 141=140+1 by decide,pre_succ,pr140]; norm_num [factor]
private theorem pr142 : pre 142=(256963674672:ℚ)/7436429 := by
  rw [show 142=141+1 by decide,pre_succ,pr141]; norm_num [factor]
private theorem pr143 : pre 143=(265824491040:ℚ)/7436429 := by
  rw [show 143=142+1 by decide,pre_succ,pr142]; norm_num [factor]
private theorem pr144 : pre 144=(274990852800:ℚ)/7436429 := by
  rw [show 144=143+1 by decide,pre_succ,pr143]; norm_num [factor]
private theorem pr145 : pre 145=(284473296000:ℚ)/7436429 := by
  rw [show 145=144+1 by decide,pre_succ,pr144]; norm_num [factor]
private theorem pr146 : pre 146=(294282720000:ℚ)/7436429 := by
  rw [show 146=145+1 by decide,pre_succ,pr145]; norm_num [factor]
private theorem pr147 : pre 147=(304430400000:ℚ)/7436429 := by
  rw [show 147=146+1 by decide,pre_succ,pr146]; norm_num [factor]
private theorem pr148 : pre 148=(314928000000:ℚ)/7436429 := by
  rw [show 148=147+1 by decide,pre_succ,pr147]; norm_num [factor]
private theorem pr149 : pre 149=(9447840000000:ℚ)/215656441 := by
  rw [show 149=148+1 by decide,pre_succ,pr148]; norm_num [factor]
private theorem pr150 : pre 150=(9762768000000:ℚ)/215656441 := by
  rw [show 150=149+1 by decide,pre_succ,pr149]; norm_num [factor]
private theorem pr151 : pre 151=(10088193600000:ℚ)/215656441 := by
  rw [show 151=150+1 by decide,pre_succ,pr150]; norm_num [factor]
private theorem pr152 : pre 152=(10424466720000:ℚ)/215656441 := by
  rw [show 152=151+1 by decide,pre_succ,pr151]; norm_num [factor]
private theorem pr153 : pre 153=(10771948944000:ℚ)/215656441 := by
  rw [show 153=152+1 by decide,pre_succ,pr152]; norm_num [factor]
private theorem pr154 : pre 154=(11131013908800:ℚ)/215656441 := by
  rw [show 154=153+1 by decide,pre_succ,pr153]; norm_num [factor]
private theorem pr155 : pre 155=(11502047705760:ℚ)/215656441 := by
  rw [show 155=154+1 by decide,pre_succ,pr154]; norm_num [factor]
private theorem pr156 : pre 156=(11885449295952:ℚ)/215656441 := by
  rw [show 156=155+1 by decide,pre_succ,pr155]; norm_num [factor]
private theorem pr157 : pre 157=(61408154695752:ℚ)/1078282205 := by
  rw [show 157=156+1 by decide,pre_succ,pr156]; norm_num [factor]
private theorem pr158 : pre 158=(317275465928052:ℚ)/5391411025 := by
  rw [show 158=157+1 by decide,pre_succ,pr157]; norm_num [factor]
private theorem pr159 : pre 159=(1639256573961602:ℚ)/26957055125 := by
  rw [show 159=158+1 by decide,pre_succ,pr158]; norm_num [factor]
private theorem pr160 : pre 160=(1692135818282944:ℚ)/26957055125 := by
  rw [show 160=159+1 by decide,pre_succ,pr159]; norm_num [factor]
private theorem pr161 : pre 161=(1746720844679168:ℚ)/26957055125 := by
  rw [show 161=160+1 by decide,pre_succ,pr160]; norm_num [factor]
private theorem pr162 : pre 162=(1803066678378496:ℚ)/26957055125 := by
  rw [show 162=161+1 by decide,pre_succ,pr161]; norm_num [factor]
private theorem pr163 : pre 163=(1861230119616512:ℚ)/26957055125 := by
  rw [show 163=162+1 by decide,pre_succ,pr162]; norm_num [factor]
private theorem pr164 : pre 164=(1921269800894464:ℚ)/26957055125 := by
  rw [show 164=163+1 by decide,pre_succ,pr163]; norm_num [factor]
private theorem pr165 : pre 165=(1983246246084608:ℚ)/26957055125 := by
  rw [show 165=164+1 by decide,pre_succ,pr164]; norm_num [factor]
private theorem pr166 : pre 166=(2047221931442176:ℚ)/26957055125 := by
  rw [show 166=165+1 by decide,pre_succ,pr165]; norm_num [factor]
private theorem pr167 : pre 167=(2113261348585472:ℚ)/26957055125 := by
  rw [show 167=166+1 by decide,pre_succ,pr166]; norm_num [factor]
private theorem pr168 : pre 168=(2181431069507584:ℚ)/26957055125 := by
  rw [show 168=167+1 by decide,pre_succ,pr167]; norm_num [factor]
private theorem pr169 : pre 169=(2251799813685248:ℚ)/26957055125 := by
  rw [show 169=168+1 by decide,pre_succ,pr168]; norm_num [factor]
private theorem pr170 : pre 170=(72057594037927936:ℚ)/835668708875 := by
  rw [show 170=169+1 by decide,pre_succ,pr169]; norm_num [factor]
private theorem pr171 : pre 171=(6755399441055744:ℚ)/75969882625 := by
  rw [show 171=170+1 by decide,pre_succ,pr170]; norm_num [factor]
private theorem first_factors : 4*(∏ i ∈ range 171,factor (6*i+7)) ≤ 100000 := by
  change pre 171 ≤ _; rw [pr171]; norm_num

private theorem approx_factors (n : ℕ) :
    4*(∏ i ∈ range n, factor (6*i+7)) ≤ 100000*(33/32:ℚ)^n := by
  by_cases small : n ≤ 171
  · have h := prod_le_prod_of_subset_of_one_le (s:=range n) (t:=range 171)
        (f:=fun i => factor (6*i+7)) (range_subset_range.mpr small)
        (fun i _ => (factor_one _).trans' zero_le_one) (fun i _ _ => factor_one _)
    have pow : (1:ℚ) ≤ (33/32:ℚ)^n := one_le_pow₀ (by norm_num)
    linarith [first_factors]
  · have hmn : 171≤n := by omega
    clear small
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction m with
    | zero =>
      have pow : (1:ℚ) ≤ (33/32:ℚ)^171 := one_le_pow₀ (by norm_num)
      simpa using (first_factors.trans (by linarith : (100000:ℚ) ≤ 100000*(33/32:ℚ)^171))
    | succ m ih =>
      change 4*(∏ i ∈ range ((171+m)+1), factor (6*i+7)) ≤ 100000*(33/32:ℚ)^((171+m)+1)
      rw [Finset.prod_range_succ, pow_succ,←mul_assoc,←mul_assoc]
      have h : 1024 ≤ 6*(171+m)+7 := by omega
      have w : factor (6*(171+m)+7) ≤ 33/32 := by
        exact (factor_anti (by decide : 0<1024) h).trans (by norm_num [factor])
      exact mul_le_mul (ih (by omega)) w (zero_le_one.trans (factor_one _)) (by positivity)

theorem prime_growth (p : ℕ → ℕ) (mono : StrictMono p) (pr : ∀j,(p j).Prime)
    (res : ∀j,p j%6=1) (onto : ∀v, v.Prime → v%6=1 → ∃j,p j=v) (n : ℕ) :
    (p n : ℚ) ≤ 10^25*(8/7:ℚ)^n := by
  let I := (range n).image p
  let P := insert 2 (insert 3 I)
  have low (j : ℕ) : 6*j+7≤p j := by
    induction j with
    | zero => have := (pr 0).two_le; have := res 0; omega
    | succ j ih =>
      have h1:=res (j+1); have h2:=res j; have h3 : p j < p (j+1) := mono (by omega); omega
  have no2 : 2∉I := by
    rintro h; obtain ⟨j,_,he⟩:=Finset.mem_image.mp h; have:=low j; omega
  have no3 : 3∉I := by
    rintro h; obtain ⟨j,_,he⟩:=Finset.mem_image.mp h; have:=low j; omega
  have product : (∏ a∈P,factor a) ≤ 100000*(33/32:ℚ)^n := by
    change (∏ a∈insert 2 (insert 3 ((range n).image p)), factor a) ≤ _
    rw [prod_insert (show 2 ∉ insert 3 I by simpa only [mem_insert,not_or] using And.intro (by decide : (2:ℕ) ≠ 3) no2),prod_insert no3,prod_image mono.injective.injOn]
    have f2 : factor 2=2 := by norm_num [factor]
    have f3 : factor 3=2 := by norm_num [factor]
    rw [f2,f3,←mul_assoc]
    have h := Finset.prod_le_prod (s:=range n) (f:=fun i => factor (p i))
        (g:=fun i => factor (6*i+7)) (fun i _ => zero_le_one.trans (factor_one _))
        (fun i _ => factor_anti (by omega) (low i))
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ)≤2*2)).trans (by norm_num; exact approx_factors n)
  let U : ℚ := 100000*(33/32:ℚ)^n
  let T := ⌊5*U⌋₊+1
  have U1 : 1 ≤ U := by
    have := one_le_pow₀ (n:=n) (by norm_num : (1:ℚ)≤33/32)
    dsimp [U]; linarith
  have lowT : 5*U < (T:ℚ) := by simpa [T] using Nat.lt_floor_add_one (5*U)
  have highT : (T:ℚ) ≤ 6*U := by
    have := Nat.floor_le (a:=5*U) (by linarith : 0≤5*U)
    dsimp [T]; push_cast; linarith
  have p_bound : p n ≤ (5*T^2)^2 := by
    by_contra! h
    have g := count_primes (T:=T) (P:=P) (by dsimp [T]; omega) (by
      intro v hp hc hb
      rcases hc with rfl|rfl|r
      · simp [P]
      · simp [P]
      obtain ⟨j,rfl⟩:=onto v hp r
      have : j<n := mono.lt_iff_lt.mp (hb.trans_lt h)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr this,rfl⟩)))
    change (T:ℚ) ≤ 5*∏ a∈P,factor a at g
    change _ ≤ U at product
    linarith
  have bound : (p n : ℚ) ≤ (5*(T:ℚ)^2)^2 := by exact_mod_cast p_bound
  calc
    _ ≤ (5*(6*U)^2)^2 := bound.trans (by gcongr)
    _ = (25*6^4*100000^4)*((33/32:ℚ)^4)^n := by dsimp [U]; rw [←pow_mul, mul_comm 4 n,pow_mul]; ring
    _ ≤ _ := by gcongr <;> norm_num
end ProgressionNorm

namespace PrimeIndex

def good (v:ℕ) := v.Prime ∧ v ≡ 1 [MOD 6]
noncomputable def p := Nat.nth good
private instance : DecidablePred good := fun v => inferInstanceAs (Decidable (v.Prime ∧ v ≡ 1 [MOD 6]))

theorem inf : (Set.ofPred good).Infinite :=
  Nat.infinite_setOfPred_prime_and_modEq (by decide : 6 ≠ 0) (by decide : Nat.Coprime 1 6)
theorem mono : StrictMono p := Nat.nth_strictMono inf
theorem mem (n:ℕ) : good (p n) := Nat.nth_mem_of_infinite inf n
theorem growth (n:ℕ) : (p n:ℚ) ≤ 10^25*(8/7:ℚ)^n :=
  ProgressionNorm.prime_growth p mono (fun n => (mem n).1) (fun n => (mem n).2)
    (fun v h r => @Nat.subset_range_nth good v ⟨h,r⟩) n

private theorem upperStep {n a b:ℕ} (prior : p n ≤ a) (lt : a<b) (hb : good b) :
    p (n+1) ≤ b := by
  by_contra! big
  exact lt.not_ge ((Nat.le_nth_of_lt_nth_succ (p:=good) big hb).trans prior)

private theorem nextStep {n a b:ℕ} (prior : p n=a) (lt:a<b) (hb:good b)
    (gap : ∀j:Fin (b-a-1), ¬good (a+1+j)) : p (n+1) = b := by
  apply le_antisymm (upperStep prior.le lt hb)
  by_contra! too
  have s : a < p (n+1) := prior ▸ mono (Nat.lt_succ_self n)
  let j : Fin (b-a-1) := ⟨p (n+1)-a-1, by omega⟩
  have bi : a+1+j.val=p (n+1) := by dsimp [j]; omega
  exact gap j (bi ▸ mem _)

private theorem index0 : p 0=7 := by
  have hn : Nat.count good 7=0 := by decide
  exact hn ▸ Nat.nth_count (p:=good) (n:=7) (by decide)

private theorem index1 : p 1=13 := nextStep index0 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index2 : p 2=19 := nextStep index1 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index3 : p 3=31 := nextStep index2 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index4 : p 4=37 := nextStep index3 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index5 : p 5=43 := nextStep index4 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index6 : p 6=61 := nextStep index5 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index7 : p 7=67 := nextStep index6 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index8 : p 8=73 := nextStep index7 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index9 : p 9=79 := nextStep index8 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index10 : p 10=97 := nextStep index9 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index11 : p 11=103 := nextStep index10 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index12 : p 12=109 := nextStep index11 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index13 : p 13=127 := nextStep index12 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index14 : p 14=139 := nextStep index13 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index15 : p 15=151 := nextStep index14 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index16 : p 16=157 := nextStep index15 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index17 : p 17=163 := nextStep index16 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index18 : p 18=181 := nextStep index17 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index19 : p 19=193 := nextStep index18 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index20 : p 20=199 := nextStep index19 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index21 : p 21=211 := nextStep index20 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index22 : p 22=223 := nextStep index21 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index23 : p 23=229 := nextStep index22 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index24 : p 24=241 := nextStep index23 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index25 : p 25=271 := nextStep index24 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index26 : p 26=277 := nextStep index25 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index27 : p 27=283 := nextStep index26 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index28 : p 28=307 := nextStep index27 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index29 : p 29=313 := nextStep index28 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index30 : p 30=331 := nextStep index29 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index31 : p 31=337 := nextStep index30 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index32 : p 32=349 := nextStep index31 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index33 : p 33=367 := nextStep index32 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index34 : p 34=373 := nextStep index33 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index35 : p 35=379 := nextStep index34 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index36 : p 36=397 := nextStep index35 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index37 : p 37=409 := nextStep index36 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index38 : p 38=421 := nextStep index37 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index39 : p 39=433 := nextStep index38 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index40 : p 40=439 := nextStep index39 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index41 : p 41=457 := nextStep index40 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index42 : p 42=463 := nextStep index41 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index43 : p 43=487 := nextStep index42 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index44 : p 44=499 := nextStep index43 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index45 : p 45=523 := nextStep index44 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index46 : p 46=541 := nextStep index45 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index47 : p 47=547 := nextStep index46 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index48 : p 48=571 := nextStep index47 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index49 : p 49=577 := nextStep index48 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index50 : p 50=601 := nextStep index49 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index51 : p 51=607 := nextStep index50 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index52 : p 52=613 := nextStep index51 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index53 : p 53=619 := nextStep index52 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index54 : p 54=631 := nextStep index53 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index55 : p 55=643 := nextStep index54 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index56 : p 56=661 := nextStep index55 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index57 : p 57=673 := nextStep index56 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index58 : p 58=691 := nextStep index57 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index59 : p 59=709 := nextStep index58 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index60 : p 60=727 := nextStep index59 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index61 : p 61=733 := nextStep index60 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index62 : p 62=739 := nextStep index61 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index63 : p 63=751 := nextStep index62 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index64 : p 64=757 := nextStep index63 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index65 : p 65=769 := nextStep index64 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index66 : p 66=787 := nextStep index65 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index67 : p 67=811 := nextStep index66 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index68 : p 68=823 := nextStep index67 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index69 : p 69=829 := nextStep index68 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index70 : p 70=853 := nextStep index69 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index71 : p 71=859 := nextStep index70 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index72 : p 72=877 := nextStep index71 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index73 : p 73=883 := nextStep index72 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index74 : p 74=907 := nextStep index73 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index75 : p 75=919 := nextStep index74 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index76 : p 76=937 := nextStep index75 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index77 : p 77=967 := nextStep index76 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index78 : p 78=991 := nextStep index77 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index79 : p 79=997 := nextStep index78 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index80 : p 80=1009 := nextStep index79 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index81 : p 81=1021 := nextStep index80 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index82 : p 82=1033 := nextStep index81 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index83 : p 83=1039 := nextStep index82 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index84 : p 84=1051 := nextStep index83 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index85 : p 85=1063 := nextStep index84 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index86 : p 86=1069 := nextStep index85 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index87 : p 87=1087 := nextStep index86 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index88 : p 88=1093 := nextStep index87 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index89 : p 89=1117 := nextStep index88 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index90 : p 90=1123 := nextStep index89 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index91 : p 91=1129 := nextStep index90 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index92 : p 92=1153 := nextStep index91 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index93 : p 93=1171 := nextStep index92 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index94 : p 94=1201 := nextStep index93 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index95 : p 95=1213 := nextStep index94 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index96 : p 96=1231 := nextStep index95 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index97 : p 97=1237 := nextStep index96 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index98 : p 98=1249 := nextStep index97 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index99 : p 99=1279 := nextStep index98 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index100 : p 100=1291 := nextStep index99 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index101 : p 101=1297 := nextStep index100 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index102 : p 102=1303 := nextStep index101 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index103 : p 103=1321 := nextStep index102 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index104 : p 104=1327 := nextStep index103 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index105 : p 105=1381 := nextStep index104 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index106 : p 106=1399 := nextStep index105 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index107 : p 107=1423 := nextStep index106 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index108 : p 108=1429 := nextStep index107 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index109 : p 109=1447 := nextStep index108 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index110 : p 110=1453 := nextStep index109 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index111 : p 111=1459 := nextStep index110 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index112 : p 112=1471 := nextStep index111 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index113 : p 113=1483 := nextStep index112 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index114 : p 114=1489 := nextStep index113 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index115 : p 115=1531 := nextStep index114 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index116 : p 116=1543 := nextStep index115 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index117 : p 117=1549 := nextStep index116 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index118 : p 118=1567 := nextStep index117 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index119 : p 119=1579 := nextStep index118 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index120 : p 120=1597 := nextStep index119 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index121 : p 121=1609 := nextStep index120 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index122 : p 122=1621 := nextStep index121 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index123 : p 123=1627 := nextStep index122 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index124 : p 124=1657 := nextStep index123 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index125 : p 125=1663 := nextStep index124 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index126 : p 126=1669 := nextStep index125 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index127 : p 127=1693 := nextStep index126 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index128 : p 128=1699 := nextStep index127 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index129 : p 129=1723 := nextStep index128 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index130 : p 130=1741 := nextStep index129 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index131 : p 131=1747 := nextStep index130 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index132 : p 132=1753 := nextStep index131 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index133 : p 133=1759 := nextStep index132 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index134 : p 134=1777 := nextStep index133 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index135 : p 135=1783 := nextStep index134 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index136 : p 136=1789 := nextStep index135 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index137 : p 137=1801 := nextStep index136 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index138 : p 138=1831 := nextStep index137 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index139 : p 139=1861 := nextStep index138 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index140 : p 140=1867 := nextStep index139 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index141 : p 141=1873 := nextStep index140 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index142 : p 142=1879 := nextStep index141 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])
private theorem index143 : p 143=1933 := nextStep index142 (by decide) ⟨by norm_num,by decide⟩ (by intro j; fin_cases j <;> norm_num [good,Nat.ModEq])

def data (n:ℕ) : ℕ := (if n<72 then (if n<36 then (if n<18 then (if n<9 then (if n<4 then (if n<2 then (if n<1 then 7 else 13) else (if n<3 then 19 else 31)) else (if n<6 then (if n<5 then 37 else 43) else (if n<7 then 61 else (if n<8 then 67 else 73)))) else (if n<13 then (if n<11 then (if n<10 then 79 else 97) else (if n<12 then 103 else 109)) else (if n<15 then (if n<14 then 127 else 139) else (if n<16 then 151 else (if n<17 then 157 else 163))))) else (if n<27 then (if n<22 then (if n<20 then (if n<19 then 181 else 193) else (if n<21 then 199 else 211)) else (if n<24 then (if n<23 then 223 else 229) else (if n<25 then 241 else (if n<26 then 271 else 277)))) else (if n<31 then (if n<29 then (if n<28 then 283 else 307) else (if n<30 then 313 else 331)) else (if n<33 then (if n<32 then 337 else 349) else (if n<34 then 367 else (if n<35 then 373 else 379)))))) else (if n<54 then (if n<45 then (if n<40 then (if n<38 then (if n<37 then 397 else 409) else (if n<39 then 421 else 433)) else (if n<42 then (if n<41 then 439 else 457) else (if n<43 then 463 else (if n<44 then 487 else 499)))) else (if n<49 then (if n<47 then (if n<46 then 523 else 541) else (if n<48 then 547 else 571)) else (if n<51 then (if n<50 then 577 else 601) else (if n<52 then 607 else (if n<53 then 613 else 619))))) else (if n<63 then (if n<58 then (if n<56 then (if n<55 then 631 else 643) else (if n<57 then 661 else 673)) else (if n<60 then (if n<59 then 691 else 709) else (if n<61 then 727 else (if n<62 then 733 else 739)))) else (if n<67 then (if n<65 then (if n<64 then 751 else 757) else (if n<66 then 769 else 787)) else (if n<69 then (if n<68 then 811 else 823) else (if n<70 then 829 else (if n<71 then 853 else 859))))))) else (if n<108 then (if n<90 then (if n<81 then (if n<76 then (if n<74 then (if n<73 then 877 else 883) else (if n<75 then 907 else 919)) else (if n<78 then (if n<77 then 937 else 967) else (if n<79 then 991 else (if n<80 then 997 else 1009)))) else (if n<85 then (if n<83 then (if n<82 then 1021 else 1033) else (if n<84 then 1039 else 1051)) else (if n<87 then (if n<86 then 1063 else 1069) else (if n<88 then 1087 else (if n<89 then 1093 else 1117))))) else (if n<99 then (if n<94 then (if n<92 then (if n<91 then 1123 else 1129) else (if n<93 then 1153 else 1171)) else (if n<96 then (if n<95 then 1201 else 1213) else (if n<97 then 1231 else (if n<98 then 1237 else 1249)))) else (if n<103 then (if n<101 then (if n<100 then 1279 else 1291) else (if n<102 then 1297 else 1303)) else (if n<105 then (if n<104 then 1321 else 1327) else (if n<106 then 1381 else (if n<107 then 1399 else 1423)))))) else (if n<126 then (if n<117 then (if n<112 then (if n<110 then (if n<109 then 1429 else 1447) else (if n<111 then 1453 else 1459)) else (if n<114 then (if n<113 then 1471 else 1483) else (if n<115 then 1489 else (if n<116 then 1531 else 1543)))) else (if n<121 then (if n<119 then (if n<118 then 1549 else 1567) else (if n<120 then 1579 else 1597)) else (if n<123 then (if n<122 then 1609 else 1621) else (if n<124 then 1627 else (if n<125 then 1657 else 1663))))) else (if n<135 then (if n<130 then (if n<128 then (if n<127 then 1669 else 1693) else (if n<129 then 1699 else 1723)) else (if n<132 then (if n<131 then 1741 else 1747) else (if n<133 then 1753 else (if n<134 then 1759 else 1777)))) else (if n<139 then (if n<137 then (if n<136 then 1783 else 1789) else (if n<138 then 1801 else 1831)) else (if n<141 then (if n<140 then 1861 else 1867) else (if n<142 then 1873 else (if n<143 then 1879 else 1933))))))))
theorem first (n:ℕ) (hn:n<144) : p n = data n := by
  interval_cases n
  · exact index0
  · exact index1
  · exact index2
  · exact index3
  · exact index4
  · exact index5
  · exact index6
  · exact index7
  · exact index8
  · exact index9
  · exact index10
  · exact index11
  · exact index12
  · exact index13
  · exact index14
  · exact index15
  · exact index16
  · exact index17
  · exact index18
  · exact index19
  · exact index20
  · exact index21
  · exact index22
  · exact index23
  · exact index24
  · exact index25
  · exact index26
  · exact index27
  · exact index28
  · exact index29
  · exact index30
  · exact index31
  · exact index32
  · exact index33
  · exact index34
  · exact index35
  · exact index36
  · exact index37
  · exact index38
  · exact index39
  · exact index40
  · exact index41
  · exact index42
  · exact index43
  · exact index44
  · exact index45
  · exact index46
  · exact index47
  · exact index48
  · exact index49
  · exact index50
  · exact index51
  · exact index52
  · exact index53
  · exact index54
  · exact index55
  · exact index56
  · exact index57
  · exact index58
  · exact index59
  · exact index60
  · exact index61
  · exact index62
  · exact index63
  · exact index64
  · exact index65
  · exact index66
  · exact index67
  · exact index68
  · exact index69
  · exact index70
  · exact index71
  · exact index72
  · exact index73
  · exact index74
  · exact index75
  · exact index76
  · exact index77
  · exact index78
  · exact index79
  · exact index80
  · exact index81
  · exact index82
  · exact index83
  · exact index84
  · exact index85
  · exact index86
  · exact index87
  · exact index88
  · exact index89
  · exact index90
  · exact index91
  · exact index92
  · exact index93
  · exact index94
  · exact index95
  · exact index96
  · exact index97
  · exact index98
  · exact index99
  · exact index100
  · exact index101
  · exact index102
  · exact index103
  · exact index104
  · exact index105
  · exact index106
  · exact index107
  · exact index108
  · exact index109
  · exact index110
  · exact index111
  · exact index112
  · exact index113
  · exact index114
  · exact index115
  · exact index116
  · exact index117
  · exact index118
  · exact index119
  · exact index120
  · exact index121
  · exact index122
  · exact index123
  · exact index124
  · exact index125
  · exact index126
  · exact index127
  · exact index128
  · exact index129
  · exact index130
  · exact index131
  · exact index132
  · exact index133
  · exact index134
  · exact index135
  · exact index136
  · exact index137
  · exact index138
  · exact index139
  · exact index140
  · exact index141
  · exact index142
  · exact index143
private theorem ub143 : p 143≤1933 := index143.le
private theorem ub144 : p 144≤1951 := upperStep ub143 (by decide) ⟨by norm_num,by decide⟩
private theorem ub145 : p 145≤1987 := upperStep ub144 (by decide) ⟨by norm_num,by decide⟩
private theorem ub146 : p 146≤1993 := upperStep ub145 (by decide) ⟨by norm_num,by decide⟩
private theorem ub147 : p 147≤1999 := upperStep ub146 (by decide) ⟨by norm_num,by decide⟩
private theorem ub148 : p 148≤2011 := upperStep ub147 (by decide) ⟨by norm_num,by decide⟩
private theorem ub149 : p 149≤2017 := upperStep ub148 (by decide) ⟨by norm_num,by decide⟩
private theorem ub150 : p 150≤2029 := upperStep ub149 (by decide) ⟨by norm_num,by decide⟩
private theorem ub151 : p 151≤2053 := upperStep ub150 (by decide) ⟨by norm_num,by decide⟩
private theorem ub152 : p 152≤2083 := upperStep ub151 (by decide) ⟨by norm_num,by decide⟩
private theorem ub153 : p 153≤2089 := upperStep ub152 (by decide) ⟨by norm_num,by decide⟩
private theorem ub154 : p 154≤2113 := upperStep ub153 (by decide) ⟨by norm_num,by decide⟩
private theorem ub155 : p 155≤2131 := upperStep ub154 (by decide) ⟨by norm_num,by decide⟩
private theorem ub156 : p 156≤2137 := upperStep ub155 (by decide) ⟨by norm_num,by decide⟩
private theorem ub157 : p 157≤2143 := upperStep ub156 (by decide) ⟨by norm_num,by decide⟩
private theorem ub158 : p 158≤2161 := upperStep ub157 (by decide) ⟨by norm_num,by decide⟩
private theorem ub159 : p 159≤2179 := upperStep ub158 (by decide) ⟨by norm_num,by decide⟩
private theorem ub160 : p 160≤2203 := upperStep ub159 (by decide) ⟨by norm_num,by decide⟩
private theorem ub161 : p 161≤2221 := upperStep ub160 (by decide) ⟨by norm_num,by decide⟩
private theorem ub162 : p 162≤2239 := upperStep ub161 (by decide) ⟨by norm_num,by decide⟩
private theorem ub163 : p 163≤2251 := upperStep ub162 (by decide) ⟨by norm_num,by decide⟩
private theorem ub164 : p 164≤2269 := upperStep ub163 (by decide) ⟨by norm_num,by decide⟩
private theorem ub165 : p 165≤2281 := upperStep ub164 (by decide) ⟨by norm_num,by decide⟩
private theorem ub166 : p 166≤2287 := upperStep ub165 (by decide) ⟨by norm_num,by decide⟩
private theorem ub167 : p 167≤2293 := upperStep ub166 (by decide) ⟨by norm_num,by decide⟩
private theorem ub168 : p 168≤2311 := upperStep ub167 (by decide) ⟨by norm_num,by decide⟩
private theorem ub169 : p 169≤2341 := upperStep ub168 (by decide) ⟨by norm_num,by decide⟩
private theorem ub170 : p 170≤2347 := upperStep ub169 (by decide) ⟨by norm_num,by decide⟩
private theorem ub171 : p 171≤2371 := upperStep ub170 (by decide) ⟨by norm_num,by decide⟩
private theorem ub172 : p 172≤2377 := upperStep ub171 (by decide) ⟨by norm_num,by decide⟩
private theorem ub173 : p 173≤2383 := upperStep ub172 (by decide) ⟨by norm_num,by decide⟩
private theorem ub174 : p 174≤2389 := upperStep ub173 (by decide) ⟨by norm_num,by decide⟩
private theorem ub175 : p 175≤2437 := upperStep ub174 (by decide) ⟨by norm_num,by decide⟩
private theorem ub176 : p 176≤2467 := upperStep ub175 (by decide) ⟨by norm_num,by decide⟩
private theorem ub177 : p 177≤2473 := upperStep ub176 (by decide) ⟨by norm_num,by decide⟩
private theorem ub178 : p 178≤2503 := upperStep ub177 (by decide) ⟨by norm_num,by decide⟩
private theorem ub179 : p 179≤2521 := upperStep ub178 (by decide) ⟨by norm_num,by decide⟩
private theorem ub180 : p 180≤2539 := upperStep ub179 (by decide) ⟨by norm_num,by decide⟩
private theorem ub181 : p 181≤2551 := upperStep ub180 (by decide) ⟨by norm_num,by decide⟩
private theorem ub182 : p 182≤2557 := upperStep ub181 (by decide) ⟨by norm_num,by decide⟩
private theorem ub183 : p 183≤2593 := upperStep ub182 (by decide) ⟨by norm_num,by decide⟩
private theorem ub184 : p 184≤2617 := upperStep ub183 (by decide) ⟨by norm_num,by decide⟩
private theorem ub185 : p 185≤2647 := upperStep ub184 (by decide) ⟨by norm_num,by decide⟩
private theorem ub186 : p 186≤2659 := upperStep ub185 (by decide) ⟨by norm_num,by decide⟩
private theorem ub187 : p 187≤2671 := upperStep ub186 (by decide) ⟨by norm_num,by decide⟩
private theorem ub188 : p 188≤2677 := upperStep ub187 (by decide) ⟨by norm_num,by decide⟩
private theorem ub189 : p 189≤2683 := upperStep ub188 (by decide) ⟨by norm_num,by decide⟩
private theorem ub190 : p 190≤2689 := upperStep ub189 (by decide) ⟨by norm_num,by decide⟩
private theorem ub191 : p 191≤2707 := upperStep ub190 (by decide) ⟨by norm_num,by decide⟩
private theorem ub192 : p 192≤2713 := upperStep ub191 (by decide) ⟨by norm_num,by decide⟩
private theorem ub193 : p 193≤2719 := upperStep ub192 (by decide) ⟨by norm_num,by decide⟩
private theorem ub194 : p 194≤2731 := upperStep ub193 (by decide) ⟨by norm_num,by decide⟩
private theorem ub195 : p 195≤2749 := upperStep ub194 (by decide) ⟨by norm_num,by decide⟩
private theorem ub196 : p 196≤2767 := upperStep ub195 (by decide) ⟨by norm_num,by decide⟩
private theorem ub197 : p 197≤2791 := upperStep ub196 (by decide) ⟨by norm_num,by decide⟩
private theorem ub198 : p 198≤2797 := upperStep ub197 (by decide) ⟨by norm_num,by decide⟩
private theorem ub199 : p 199≤2803 := upperStep ub198 (by decide) ⟨by norm_num,by decide⟩
private theorem ub200 : p 200≤2833 := upperStep ub199 (by decide) ⟨by norm_num,by decide⟩
private theorem ub201 : p 201≤2851 := upperStep ub200 (by decide) ⟨by norm_num,by decide⟩
private theorem ub202 : p 202≤2857 := upperStep ub201 (by decide) ⟨by norm_num,by decide⟩
private theorem ub203 : p 203≤2887 := upperStep ub202 (by decide) ⟨by norm_num,by decide⟩
private theorem ub204 : p 204≤2917 := upperStep ub203 (by decide) ⟨by norm_num,by decide⟩
private theorem ub205 : p 205≤2953 := upperStep ub204 (by decide) ⟨by norm_num,by decide⟩
private theorem ub206 : p 206≤2971 := upperStep ub205 (by decide) ⟨by norm_num,by decide⟩
private theorem ub207 : p 207≤3001 := upperStep ub206 (by decide) ⟨by norm_num,by decide⟩
private theorem ub208 : p 208≤3019 := upperStep ub207 (by decide) ⟨by norm_num,by decide⟩
private theorem ub209 : p 209≤3037 := upperStep ub208 (by decide) ⟨by norm_num,by decide⟩
private theorem ub210 : p 210≤3049 := upperStep ub209 (by decide) ⟨by norm_num,by decide⟩
private theorem ub211 : p 211≤3061 := upperStep ub210 (by decide) ⟨by norm_num,by decide⟩
private theorem ub212 : p 212≤3067 := upperStep ub211 (by decide) ⟨by norm_num,by decide⟩
private theorem ub213 : p 213≤3079 := upperStep ub212 (by decide) ⟨by norm_num,by decide⟩
private theorem ub214 : p 214≤3109 := upperStep ub213 (by decide) ⟨by norm_num,by decide⟩
private theorem ub215 : p 215≤3121 := upperStep ub214 (by decide) ⟨by norm_num,by decide⟩
private theorem ub216 : p 216≤3163 := upperStep ub215 (by decide) ⟨by norm_num,by decide⟩
private theorem ub217 : p 217≤3169 := upperStep ub216 (by decide) ⟨by norm_num,by decide⟩
private theorem ub218 : p 218≤3181 := upperStep ub217 (by decide) ⟨by norm_num,by decide⟩
private theorem ub219 : p 219≤3187 := upperStep ub218 (by decide) ⟨by norm_num,by decide⟩
private theorem ub220 : p 220≤3217 := upperStep ub219 (by decide) ⟨by norm_num,by decide⟩
private theorem ub221 : p 221≤3229 := upperStep ub220 (by decide) ⟨by norm_num,by decide⟩
private theorem ub222 : p 222≤3253 := upperStep ub221 (by decide) ⟨by norm_num,by decide⟩
private theorem ub223 : p 223≤3259 := upperStep ub222 (by decide) ⟨by norm_num,by decide⟩
private theorem ub224 : p 224≤3271 := upperStep ub223 (by decide) ⟨by norm_num,by decide⟩
private theorem ub225 : p 225≤3301 := upperStep ub224 (by decide) ⟨by norm_num,by decide⟩
private theorem ub226 : p 226≤3307 := upperStep ub225 (by decide) ⟨by norm_num,by decide⟩
private theorem ub227 : p 227≤3313 := upperStep ub226 (by decide) ⟨by norm_num,by decide⟩
private theorem ub228 : p 228≤3319 := upperStep ub227 (by decide) ⟨by norm_num,by decide⟩
private theorem ub229 : p 229≤3331 := upperStep ub228 (by decide) ⟨by norm_num,by decide⟩
private theorem ub230 : p 230≤3343 := upperStep ub229 (by decide) ⟨by norm_num,by decide⟩
private theorem ub231 : p 231≤3361 := upperStep ub230 (by decide) ⟨by norm_num,by decide⟩
private theorem ub232 : p 232≤3373 := upperStep ub231 (by decide) ⟨by norm_num,by decide⟩
private theorem ub233 : p 233≤3391 := upperStep ub232 (by decide) ⟨by norm_num,by decide⟩
private theorem ub234 : p 234≤3433 := upperStep ub233 (by decide) ⟨by norm_num,by decide⟩
private theorem ub235 : p 235≤3457 := upperStep ub234 (by decide) ⟨by norm_num,by decide⟩
private theorem ub236 : p 236≤3463 := upperStep ub235 (by decide) ⟨by norm_num,by decide⟩
private theorem ub237 : p 237≤3469 := upperStep ub236 (by decide) ⟨by norm_num,by decide⟩
private theorem ub238 : p 238≤3499 := upperStep ub237 (by decide) ⟨by norm_num,by decide⟩
private theorem ub239 : p 239≤3511 := upperStep ub238 (by decide) ⟨by norm_num,by decide⟩
private theorem ub240 : p 240≤3517 := upperStep ub239 (by decide) ⟨by norm_num,by decide⟩
private theorem ub241 : p 241≤3529 := upperStep ub240 (by decide) ⟨by norm_num,by decide⟩
private theorem ub242 : p 242≤3541 := upperStep ub241 (by decide) ⟨by norm_num,by decide⟩
private theorem ub243 : p 243≤3547 := upperStep ub242 (by decide) ⟨by norm_num,by decide⟩
private theorem ub244 : p 244≤3559 := upperStep ub243 (by decide) ⟨by norm_num,by decide⟩
private theorem ub245 : p 245≤3571 := upperStep ub244 (by decide) ⟨by norm_num,by decide⟩
private theorem ub246 : p 246≤3583 := upperStep ub245 (by decide) ⟨by norm_num,by decide⟩
private theorem ub247 : p 247≤3607 := upperStep ub246 (by decide) ⟨by norm_num,by decide⟩
private theorem ub248 : p 248≤3613 := upperStep ub247 (by decide) ⟨by norm_num,by decide⟩
private theorem ub249 : p 249≤3631 := upperStep ub248 (by decide) ⟨by norm_num,by decide⟩
private theorem ub250 : p 250≤3637 := upperStep ub249 (by decide) ⟨by norm_num,by decide⟩
private theorem ub251 : p 251≤3643 := upperStep ub250 (by decide) ⟨by norm_num,by decide⟩
private theorem ub252 : p 252≤3673 := upperStep ub251 (by decide) ⟨by norm_num,by decide⟩
private theorem ub253 : p 253≤3691 := upperStep ub252 (by decide) ⟨by norm_num,by decide⟩
private theorem ub254 : p 254≤3697 := upperStep ub253 (by decide) ⟨by norm_num,by decide⟩
private theorem ub255 : p 255≤3709 := upperStep ub254 (by decide) ⟨by norm_num,by decide⟩
private theorem ub256 : p 256≤3727 := upperStep ub255 (by decide) ⟨by norm_num,by decide⟩
private theorem ub257 : p 257≤3733 := upperStep ub256 (by decide) ⟨by norm_num,by decide⟩
private theorem ub258 : p 258≤3739 := upperStep ub257 (by decide) ⟨by norm_num,by decide⟩
private theorem ub259 : p 259≤3769 := upperStep ub258 (by decide) ⟨by norm_num,by decide⟩
private theorem ub260 : p 260≤3793 := upperStep ub259 (by decide) ⟨by norm_num,by decide⟩
private theorem ub261 : p 261≤3823 := upperStep ub260 (by decide) ⟨by norm_num,by decide⟩
private theorem ub262 : p 262≤3847 := upperStep ub261 (by decide) ⟨by norm_num,by decide⟩
private theorem ub263 : p 263≤3853 := upperStep ub262 (by decide) ⟨by norm_num,by decide⟩
private theorem ub264 : p 264≤3877 := upperStep ub263 (by decide) ⟨by norm_num,by decide⟩
private theorem ub265 : p 265≤3889 := upperStep ub264 (by decide) ⟨by norm_num,by decide⟩
private theorem ub266 : p 266≤3907 := upperStep ub265 (by decide) ⟨by norm_num,by decide⟩
private theorem ub267 : p 267≤3919 := upperStep ub266 (by decide) ⟨by norm_num,by decide⟩
private theorem ub268 : p 268≤3931 := upperStep ub267 (by decide) ⟨by norm_num,by decide⟩
private theorem ub269 : p 269≤3943 := upperStep ub268 (by decide) ⟨by norm_num,by decide⟩
private theorem ub270 : p 270≤3967 := upperStep ub269 (by decide) ⟨by norm_num,by decide⟩
private theorem ub271 : p 271≤4003 := upperStep ub270 (by decide) ⟨by norm_num,by decide⟩
private theorem ub272 : p 272≤4021 := upperStep ub271 (by decide) ⟨by norm_num,by decide⟩
private theorem ub273 : p 273≤4027 := upperStep ub272 (by decide) ⟨by norm_num,by decide⟩
private theorem ub274 : p 274≤4051 := upperStep ub273 (by decide) ⟨by norm_num,by decide⟩
private theorem ub275 : p 275≤4057 := upperStep ub274 (by decide) ⟨by norm_num,by decide⟩
private theorem ub276 : p 276≤4093 := upperStep ub275 (by decide) ⟨by norm_num,by decide⟩
private theorem ub277 : p 277≤4099 := upperStep ub276 (by decide) ⟨by norm_num,by decide⟩
private theorem ub278 : p 278≤4111 := upperStep ub277 (by decide) ⟨by norm_num,by decide⟩
private theorem ub279 : p 279≤4129 := upperStep ub278 (by decide) ⟨by norm_num,by decide⟩
private theorem ub280 : p 280≤4153 := upperStep ub279 (by decide) ⟨by norm_num,by decide⟩
private theorem ub281 : p 281≤4159 := upperStep ub280 (by decide) ⟨by norm_num,by decide⟩
private theorem ub282 : p 282≤4177 := upperStep ub281 (by decide) ⟨by norm_num,by decide⟩
private theorem ub283 : p 283≤4201 := upperStep ub282 (by decide) ⟨by norm_num,by decide⟩
private theorem ub284 : p 284≤4219 := upperStep ub283 (by decide) ⟨by norm_num,by decide⟩
private theorem ub285 : p 285≤4231 := upperStep ub284 (by decide) ⟨by norm_num,by decide⟩
private theorem ub286 : p 286≤4243 := upperStep ub285 (by decide) ⟨by norm_num,by decide⟩
private theorem ub287 : p 287≤4261 := upperStep ub286 (by decide) ⟨by norm_num,by decide⟩
private theorem ub288 : p 288≤4273 := upperStep ub287 (by decide) ⟨by norm_num,by decide⟩
private theorem ub289 : p 289≤4297 := upperStep ub288 (by decide) ⟨by norm_num,by decide⟩
private theorem ub290 : p 290≤4327 := upperStep ub289 (by decide) ⟨by norm_num,by decide⟩
private theorem ub291 : p 291≤4339 := upperStep ub290 (by decide) ⟨by norm_num,by decide⟩
private theorem ub292 : p 292≤4357 := upperStep ub291 (by decide) ⟨by norm_num,by decide⟩
private theorem ub293 : p 293≤4363 := upperStep ub292 (by decide) ⟨by norm_num,by decide⟩
private theorem ub294 : p 294≤4423 := upperStep ub293 (by decide) ⟨by norm_num,by decide⟩
private theorem ub295 : p 295≤4441 := upperStep ub294 (by decide) ⟨by norm_num,by decide⟩
private theorem ub296 : p 296≤4447 := upperStep ub295 (by decide) ⟨by norm_num,by decide⟩
private theorem ub297 : p 297≤4483 := upperStep ub296 (by decide) ⟨by norm_num,by decide⟩
private theorem ub298 : p 298≤4507 := upperStep ub297 (by decide) ⟨by norm_num,by decide⟩
private theorem ub299 : p 299≤4513 := upperStep ub298 (by decide) ⟨by norm_num,by decide⟩
private theorem ub300 : p 300≤4519 := upperStep ub299 (by decide) ⟨by norm_num,by decide⟩
private theorem ub301 : p 301≤4549 := upperStep ub300 (by decide) ⟨by norm_num,by decide⟩
private theorem ub302 : p 302≤4561 := upperStep ub301 (by decide) ⟨by norm_num,by decide⟩
private theorem ub303 : p 303≤4567 := upperStep ub302 (by decide) ⟨by norm_num,by decide⟩
private theorem ub304 : p 304≤4591 := upperStep ub303 (by decide) ⟨by norm_num,by decide⟩
private theorem ub305 : p 305≤4597 := upperStep ub304 (by decide) ⟨by norm_num,by decide⟩
private theorem ub306 : p 306≤4603 := upperStep ub305 (by decide) ⟨by norm_num,by decide⟩
private theorem ub307 : p 307≤4621 := upperStep ub306 (by decide) ⟨by norm_num,by decide⟩
private theorem ub308 : p 308≤4639 := upperStep ub307 (by decide) ⟨by norm_num,by decide⟩
private theorem ub309 : p 309≤4651 := upperStep ub308 (by decide) ⟨by norm_num,by decide⟩
private theorem ub310 : p 310≤4657 := upperStep ub309 (by decide) ⟨by norm_num,by decide⟩
private theorem ub311 : p 311≤4663 := upperStep ub310 (by decide) ⟨by norm_num,by decide⟩
private theorem ub312 : p 312≤4723 := upperStep ub311 (by decide) ⟨by norm_num,by decide⟩
private theorem ub313 : p 313≤4729 := upperStep ub312 (by decide) ⟨by norm_num,by decide⟩
private theorem ub314 : p 314≤4759 := upperStep ub313 (by decide) ⟨by norm_num,by decide⟩
private theorem ub315 : p 315≤4783 := upperStep ub314 (by decide) ⟨by norm_num,by decide⟩
private theorem ub316 : p 316≤4789 := upperStep ub315 (by decide) ⟨by norm_num,by decide⟩
private theorem ub317 : p 317≤4801 := upperStep ub316 (by decide) ⟨by norm_num,by decide⟩
private theorem ub318 : p 318≤4813 := upperStep ub317 (by decide) ⟨by norm_num,by decide⟩
private theorem ub319 : p 319≤4831 := upperStep ub318 (by decide) ⟨by norm_num,by decide⟩
private theorem ub320 : p 320≤4861 := upperStep ub319 (by decide) ⟨by norm_num,by decide⟩
private theorem ub321 : p 321≤4903 := upperStep ub320 (by decide) ⟨by norm_num,by decide⟩
private theorem ub322 : p 322≤4909 := upperStep ub321 (by decide) ⟨by norm_num,by decide⟩
private theorem ub323 : p 323≤4933 := upperStep ub322 (by decide) ⟨by norm_num,by decide⟩
private theorem ub324 : p 324≤4951 := upperStep ub323 (by decide) ⟨by norm_num,by decide⟩
private theorem ub325 : p 325≤4957 := upperStep ub324 (by decide) ⟨by norm_num,by decide⟩
private theorem ub326 : p 326≤4969 := upperStep ub325 (by decide) ⟨by norm_num,by decide⟩
private theorem ub327 : p 327≤4987 := upperStep ub326 (by decide) ⟨by norm_num,by decide⟩
private theorem ub328 : p 328≤4993 := upperStep ub327 (by decide) ⟨by norm_num,by decide⟩
private theorem ub329 : p 329≤4999 := upperStep ub328 (by decide) ⟨by norm_num,by decide⟩
private theorem ub330 : p 330≤5011 := upperStep ub329 (by decide) ⟨by norm_num,by decide⟩
private theorem ub331 : p 331≤5023 := upperStep ub330 (by decide) ⟨by norm_num,by decide⟩
private theorem ub332 : p 332≤5059 := upperStep ub331 (by decide) ⟨by norm_num,by decide⟩
private theorem ub333 : p 333≤5077 := upperStep ub332 (by decide) ⟨by norm_num,by decide⟩
private theorem ub334 : p 334≤5101 := upperStep ub333 (by decide) ⟨by norm_num,by decide⟩
private theorem ub335 : p 335≤5107 := upperStep ub334 (by decide) ⟨by norm_num,by decide⟩
private theorem ub336 : p 336≤5113 := upperStep ub335 (by decide) ⟨by norm_num,by decide⟩
private theorem ub337 : p 337≤5119 := upperStep ub336 (by decide) ⟨by norm_num,by decide⟩
private theorem ub338 : p 338≤5167 := upperStep ub337 (by decide) ⟨by norm_num,by decide⟩
private theorem ub339 : p 339≤5179 := upperStep ub338 (by decide) ⟨by norm_num,by decide⟩
private theorem ub340 : p 340≤5197 := upperStep ub339 (by decide) ⟨by norm_num,by decide⟩
private theorem ub341 : p 341≤5209 := upperStep ub340 (by decide) ⟨by norm_num,by decide⟩
private theorem ub342 : p 342≤5227 := upperStep ub341 (by decide) ⟨by norm_num,by decide⟩
private theorem ub343 : p 343≤5233 := upperStep ub342 (by decide) ⟨by norm_num,by decide⟩
private theorem ub344 : p 344≤5281 := upperStep ub343 (by decide) ⟨by norm_num,by decide⟩
private theorem ub345 : p 345≤5323 := upperStep ub344 (by decide) ⟨by norm_num,by decide⟩
private theorem ub346 : p 346≤5347 := upperStep ub345 (by decide) ⟨by norm_num,by decide⟩
private theorem ub347 : p 347≤5407 := upperStep ub346 (by decide) ⟨by norm_num,by decide⟩
private theorem ub348 : p 348≤5413 := upperStep ub347 (by decide) ⟨by norm_num,by decide⟩
private theorem ub349 : p 349≤5419 := upperStep ub348 (by decide) ⟨by norm_num,by decide⟩
private theorem ub350 : p 350≤5431 := upperStep ub349 (by decide) ⟨by norm_num,by decide⟩
private theorem ub351 : p 351≤5437 := upperStep ub350 (by decide) ⟨by norm_num,by decide⟩
private theorem ub352 : p 352≤5443 := upperStep ub351 (by decide) ⟨by norm_num,by decide⟩
private theorem ub353 : p 353≤5449 := upperStep ub352 (by decide) ⟨by norm_num,by decide⟩
private theorem ub354 : p 354≤5479 := upperStep ub353 (by decide) ⟨by norm_num,by decide⟩
private theorem ub355 : p 355≤5503 := upperStep ub354 (by decide) ⟨by norm_num,by decide⟩
private theorem ub356 : p 356≤5521 := upperStep ub355 (by decide) ⟨by norm_num,by decide⟩
private theorem ub357 : p 357≤5527 := upperStep ub356 (by decide) ⟨by norm_num,by decide⟩
private theorem ub358 : p 358≤5557 := upperStep ub357 (by decide) ⟨by norm_num,by decide⟩
private theorem ub359 : p 359≤5563 := upperStep ub358 (by decide) ⟨by norm_num,by decide⟩
private theorem ub360 : p 360≤5569 := upperStep ub359 (by decide) ⟨by norm_num,by decide⟩
private theorem ub361 : p 361≤5581 := upperStep ub360 (by decide) ⟨by norm_num,by decide⟩
private theorem ub362 : p 362≤5623 := upperStep ub361 (by decide) ⟨by norm_num,by decide⟩
private theorem ub363 : p 363≤5641 := upperStep ub362 (by decide) ⟨by norm_num,by decide⟩
private theorem ub364 : p 364≤5647 := upperStep ub363 (by decide) ⟨by norm_num,by decide⟩
private theorem ub365 : p 365≤5653 := upperStep ub364 (by decide) ⟨by norm_num,by decide⟩
private theorem ub366 : p 366≤5659 := upperStep ub365 (by decide) ⟨by norm_num,by decide⟩
private theorem ub367 : p 367≤5683 := upperStep ub366 (by decide) ⟨by norm_num,by decide⟩
private theorem ub368 : p 368≤5689 := upperStep ub367 (by decide) ⟨by norm_num,by decide⟩
private theorem ub369 : p 369≤5701 := upperStep ub368 (by decide) ⟨by norm_num,by decide⟩
private theorem ub370 : p 370≤5737 := upperStep ub369 (by decide) ⟨by norm_num,by decide⟩
private theorem ub371 : p 371≤5743 := upperStep ub370 (by decide) ⟨by norm_num,by decide⟩
private theorem ub372 : p 372≤5749 := upperStep ub371 (by decide) ⟨by norm_num,by decide⟩
private theorem ub373 : p 373≤5779 := upperStep ub372 (by decide) ⟨by norm_num,by decide⟩
private theorem ub374 : p 374≤5791 := upperStep ub373 (by decide) ⟨by norm_num,by decide⟩
private theorem ub375 : p 375≤5821 := upperStep ub374 (by decide) ⟨by norm_num,by decide⟩
private theorem ub376 : p 376≤5827 := upperStep ub375 (by decide) ⟨by norm_num,by decide⟩
private theorem ub377 : p 377≤5839 := upperStep ub376 (by decide) ⟨by norm_num,by decide⟩
private theorem ub378 : p 378≤5851 := upperStep ub377 (by decide) ⟨by norm_num,by decide⟩
private theorem ub379 : p 379≤5857 := upperStep ub378 (by decide) ⟨by norm_num,by decide⟩
private theorem ub380 : p 380≤5869 := upperStep ub379 (by decide) ⟨by norm_num,by decide⟩
private theorem ub381 : p 381≤5881 := upperStep ub380 (by decide) ⟨by norm_num,by decide⟩
private theorem ub382 : p 382≤5923 := upperStep ub381 (by decide) ⟨by norm_num,by decide⟩
private theorem ub383 : p 383≤5953 := upperStep ub382 (by decide) ⟨by norm_num,by decide⟩
private theorem ub384 : p 384≤6007 := upperStep ub383 (by decide) ⟨by norm_num,by decide⟩
private theorem ub385 : p 385≤6037 := upperStep ub384 (by decide) ⟨by norm_num,by decide⟩
private theorem ub386 : p 386≤6043 := upperStep ub385 (by decide) ⟨by norm_num,by decide⟩
private theorem ub387 : p 387≤6067 := upperStep ub386 (by decide) ⟨by norm_num,by decide⟩
private theorem ub388 : p 388≤6073 := upperStep ub387 (by decide) ⟨by norm_num,by decide⟩
private theorem ub389 : p 389≤6079 := upperStep ub388 (by decide) ⟨by norm_num,by decide⟩
private theorem ub390 : p 390≤6091 := upperStep ub389 (by decide) ⟨by norm_num,by decide⟩
private theorem ub391 : p 391≤6121 := upperStep ub390 (by decide) ⟨by norm_num,by decide⟩
private theorem ub392 : p 392≤6133 := upperStep ub391 (by decide) ⟨by norm_num,by decide⟩
private theorem ub393 : p 393≤6151 := upperStep ub392 (by decide) ⟨by norm_num,by decide⟩
private theorem ub394 : p 394≤6163 := upperStep ub393 (by decide) ⟨by norm_num,by decide⟩
private theorem ub395 : p 395≤6199 := upperStep ub394 (by decide) ⟨by norm_num,by decide⟩
private theorem ub396 : p 396≤6211 := upperStep ub395 (by decide) ⟨by norm_num,by decide⟩
private theorem ub397 : p 397≤6217 := upperStep ub396 (by decide) ⟨by norm_num,by decide⟩
private theorem ub398 : p 398≤6229 := upperStep ub397 (by decide) ⟨by norm_num,by decide⟩
private theorem ub399 : p 399≤6247 := upperStep ub398 (by decide) ⟨by norm_num,by decide⟩
private theorem ub400 : p 400≤6271 := upperStep ub399 (by decide) ⟨by norm_num,by decide⟩
private theorem ub401 : p 401≤6277 := upperStep ub400 (by decide) ⟨by norm_num,by decide⟩
private theorem ub402 : p 402≤6301 := upperStep ub401 (by decide) ⟨by norm_num,by decide⟩
private theorem ub403 : p 403≤6337 := upperStep ub402 (by decide) ⟨by norm_num,by decide⟩
private theorem ub404 : p 404≤6343 := upperStep ub403 (by decide) ⟨by norm_num,by decide⟩
private theorem ub405 : p 405≤6361 := upperStep ub404 (by decide) ⟨by norm_num,by decide⟩
private theorem ub406 : p 406≤6367 := upperStep ub405 (by decide) ⟨by norm_num,by decide⟩
private theorem ub407 : p 407≤6373 := upperStep ub406 (by decide) ⟨by norm_num,by decide⟩
private theorem ub408 : p 408≤6379 := upperStep ub407 (by decide) ⟨by norm_num,by decide⟩
private theorem ub409 : p 409≤6397 := upperStep ub408 (by decide) ⟨by norm_num,by decide⟩
private theorem ub410 : p 410≤6421 := upperStep ub409 (by decide) ⟨by norm_num,by decide⟩
private theorem ub411 : p 411≤6427 := upperStep ub410 (by decide) ⟨by norm_num,by decide⟩
private theorem ub412 : p 412≤6451 := upperStep ub411 (by decide) ⟨by norm_num,by decide⟩
private theorem ub413 : p 413≤6469 := upperStep ub412 (by decide) ⟨by norm_num,by decide⟩
private theorem ub414 : p 414≤6481 := upperStep ub413 (by decide) ⟨by norm_num,by decide⟩
private theorem ub415 : p 415≤6529 := upperStep ub414 (by decide) ⟨by norm_num,by decide⟩
private theorem ub416 : p 416≤6547 := upperStep ub415 (by decide) ⟨by norm_num,by decide⟩
private theorem ub417 : p 417≤6553 := upperStep ub416 (by decide) ⟨by norm_num,by decide⟩
private theorem ub418 : p 418≤6571 := upperStep ub417 (by decide) ⟨by norm_num,by decide⟩
private theorem ub419 : p 419≤6577 := upperStep ub418 (by decide) ⟨by norm_num,by decide⟩
private theorem ub420 : p 420≤6607 := upperStep ub419 (by decide) ⟨by norm_num,by decide⟩
private theorem ub421 : p 421≤6619 := upperStep ub420 (by decide) ⟨by norm_num,by decide⟩
private theorem ub422 : p 422≤6637 := upperStep ub421 (by decide) ⟨by norm_num,by decide⟩
private theorem ub423 : p 423≤6661 := upperStep ub422 (by decide) ⟨by norm_num,by decide⟩
private theorem ub424 : p 424≤6673 := upperStep ub423 (by decide) ⟨by norm_num,by decide⟩
private theorem ub425 : p 425≤6679 := upperStep ub424 (by decide) ⟨by norm_num,by decide⟩
private theorem ub426 : p 426≤6691 := upperStep ub425 (by decide) ⟨by norm_num,by decide⟩
private theorem ub427 : p 427≤6703 := upperStep ub426 (by decide) ⟨by norm_num,by decide⟩
private theorem ub428 : p 428≤6709 := upperStep ub427 (by decide) ⟨by norm_num,by decide⟩
private theorem ub429 : p 429≤6733 := upperStep ub428 (by decide) ⟨by norm_num,by decide⟩
private theorem ub430 : p 430≤6763 := upperStep ub429 (by decide) ⟨by norm_num,by decide⟩
private theorem ub431 : p 431≤6781 := upperStep ub430 (by decide) ⟨by norm_num,by decide⟩
private theorem ub432 : p 432≤6793 := upperStep ub431 (by decide) ⟨by norm_num,by decide⟩
private theorem ub433 : p 433≤6823 := upperStep ub432 (by decide) ⟨by norm_num,by decide⟩
private theorem ub434 : p 434≤6829 := upperStep ub433 (by decide) ⟨by norm_num,by decide⟩
private theorem ub435 : p 435≤6841 := upperStep ub434 (by decide) ⟨by norm_num,by decide⟩
private theorem ub436 : p 436≤6871 := upperStep ub435 (by decide) ⟨by norm_num,by decide⟩
private theorem ub437 : p 437≤6883 := upperStep ub436 (by decide) ⟨by norm_num,by decide⟩
private theorem ub438 : p 438≤6907 := upperStep ub437 (by decide) ⟨by norm_num,by decide⟩
private theorem ub439 : p 439≤6949 := upperStep ub438 (by decide) ⟨by norm_num,by decide⟩
private theorem ub440 : p 440≤6961 := upperStep ub439 (by decide) ⟨by norm_num,by decide⟩
private theorem ub441 : p 441≤6967 := upperStep ub440 (by decide) ⟨by norm_num,by decide⟩
private theorem ub442 : p 442≤6991 := upperStep ub441 (by decide) ⟨by norm_num,by decide⟩
private theorem ub443 : p 443≤6997 := upperStep ub442 (by decide) ⟨by norm_num,by decide⟩
private theorem ub444 : p 444≤7027 := upperStep ub443 (by decide) ⟨by norm_num,by decide⟩
private theorem ub445 : p 445≤7039 := upperStep ub444 (by decide) ⟨by norm_num,by decide⟩
private theorem ub446 : p 446≤7057 := upperStep ub445 (by decide) ⟨by norm_num,by decide⟩
private theorem ub447 : p 447≤7069 := upperStep ub446 (by decide) ⟨by norm_num,by decide⟩
private theorem ub448 : p 448≤7129 := upperStep ub447 (by decide) ⟨by norm_num,by decide⟩
private theorem ub449 : p 449≤7159 := upperStep ub448 (by decide) ⟨by norm_num,by decide⟩
private theorem ub450 : p 450≤7177 := upperStep ub449 (by decide) ⟨by norm_num,by decide⟩
private theorem ub451 : p 451≤7207 := upperStep ub450 (by decide) ⟨by norm_num,by decide⟩
private theorem ub452 : p 452≤7213 := upperStep ub451 (by decide) ⟨by norm_num,by decide⟩
private theorem ub453 : p 453≤7219 := upperStep ub452 (by decide) ⟨by norm_num,by decide⟩
private theorem ub454 : p 454≤7237 := upperStep ub453 (by decide) ⟨by norm_num,by decide⟩
private theorem ub455 : p 455≤7243 := upperStep ub454 (by decide) ⟨by norm_num,by decide⟩
private theorem ub456 : p 456≤7297 := upperStep ub455 (by decide) ⟨by norm_num,by decide⟩
private theorem ub457 : p 457≤7309 := upperStep ub456 (by decide) ⟨by norm_num,by decide⟩
private theorem ub458 : p 458≤7321 := upperStep ub457 (by decide) ⟨by norm_num,by decide⟩
private theorem ub459 : p 459≤7333 := upperStep ub458 (by decide) ⟨by norm_num,by decide⟩
private theorem ub460 : p 460≤7351 := upperStep ub459 (by decide) ⟨by norm_num,by decide⟩
private theorem ub461 : p 461≤7369 := upperStep ub460 (by decide) ⟨by norm_num,by decide⟩
private theorem ub462 : p 462≤7393 := upperStep ub461 (by decide) ⟨by norm_num,by decide⟩
private theorem ub463 : p 463≤7411 := upperStep ub462 (by decide) ⟨by norm_num,by decide⟩
private theorem ub464 : p 464≤7417 := upperStep ub463 (by decide) ⟨by norm_num,by decide⟩
private theorem ub465 : p 465≤7459 := upperStep ub464 (by decide) ⟨by norm_num,by decide⟩
private theorem ub466 : p 466≤7477 := upperStep ub465 (by decide) ⟨by norm_num,by decide⟩
private theorem ub467 : p 467≤7489 := upperStep ub466 (by decide) ⟨by norm_num,by decide⟩
private theorem ub468 : p 468≤7507 := upperStep ub467 (by decide) ⟨by norm_num,by decide⟩
private theorem ub469 : p 469≤7537 := upperStep ub468 (by decide) ⟨by norm_num,by decide⟩
private theorem ub470 : p 470≤7549 := upperStep ub469 (by decide) ⟨by norm_num,by decide⟩
private theorem ub471 : p 471≤7561 := upperStep ub470 (by decide) ⟨by norm_num,by decide⟩
private theorem ub472 : p 472≤7573 := upperStep ub471 (by decide) ⟨by norm_num,by decide⟩
private theorem ub473 : p 473≤7591 := upperStep ub472 (by decide) ⟨by norm_num,by decide⟩
private theorem ub474 : p 474≤7603 := upperStep ub473 (by decide) ⟨by norm_num,by decide⟩
private theorem ub475 : p 475≤7621 := upperStep ub474 (by decide) ⟨by norm_num,by decide⟩
private theorem ub476 : p 476≤7639 := upperStep ub475 (by decide) ⟨by norm_num,by decide⟩
private theorem ub477 : p 477≤7669 := upperStep ub476 (by decide) ⟨by norm_num,by decide⟩
private theorem ub478 : p 478≤7681 := upperStep ub477 (by decide) ⟨by norm_num,by decide⟩
private theorem ub479 : p 479≤7687 := upperStep ub478 (by decide) ⟨by norm_num,by decide⟩
private theorem ub480 : p 480≤7699 := upperStep ub479 (by decide) ⟨by norm_num,by decide⟩
private theorem ub481 : p 481≤7717 := upperStep ub480 (by decide) ⟨by norm_num,by decide⟩
private theorem ub482 : p 482≤7723 := upperStep ub481 (by decide) ⟨by norm_num,by decide⟩
private theorem ub483 : p 483≤7741 := upperStep ub482 (by decide) ⟨by norm_num,by decide⟩
private theorem ub484 : p 484≤7753 := upperStep ub483 (by decide) ⟨by norm_num,by decide⟩
private theorem ub485 : p 485≤7759 := upperStep ub484 (by decide) ⟨by norm_num,by decide⟩
private theorem ub486 : p 486≤7789 := upperStep ub485 (by decide) ⟨by norm_num,by decide⟩
private theorem ub487 : p 487≤7867 := upperStep ub486 (by decide) ⟨by norm_num,by decide⟩
private theorem ub488 : p 488≤7873 := upperStep ub487 (by decide) ⟨by norm_num,by decide⟩
private theorem ub489 : p 489≤7879 := upperStep ub488 (by decide) ⟨by norm_num,by decide⟩
private theorem ub490 : p 490≤7927 := upperStep ub489 (by decide) ⟨by norm_num,by decide⟩
private theorem ub491 : p 491≤7933 := upperStep ub490 (by decide) ⟨by norm_num,by decide⟩
private theorem ub492 : p 492≤7951 := upperStep ub491 (by decide) ⟨by norm_num,by decide⟩
private theorem ub493 : p 493≤7963 := upperStep ub492 (by decide) ⟨by norm_num,by decide⟩
private theorem ub494 : p 494≤7993 := upperStep ub493 (by decide) ⟨by norm_num,by decide⟩
private theorem ub495 : p 495≤8011 := upperStep ub494 (by decide) ⟨by norm_num,by decide⟩
private theorem ub496 : p 496≤8017 := upperStep ub495 (by decide) ⟨by norm_num,by decide⟩
private theorem ub497 : p 497≤8053 := upperStep ub496 (by decide) ⟨by norm_num,by decide⟩
private theorem ub498 : p 498≤8059 := upperStep ub497 (by decide) ⟨by norm_num,by decide⟩
private theorem ub499 : p 499≤8089 := upperStep ub498 (by decide) ⟨by norm_num,by decide⟩
private theorem ub500 : p 500≤8101 := upperStep ub499 (by decide) ⟨by norm_num,by decide⟩
private theorem ub501 : p 501≤8161 := upperStep ub500 (by decide) ⟨by norm_num,by decide⟩
private theorem ub502 : p 502≤8167 := upperStep ub501 (by decide) ⟨by norm_num,by decide⟩
private theorem ub503 : p 503≤8179 := upperStep ub502 (by decide) ⟨by norm_num,by decide⟩
private theorem ub504 : p 504≤8191 := upperStep ub503 (by decide) ⟨by norm_num,by decide⟩
private theorem ub505 : p 505≤8209 := upperStep ub504 (by decide) ⟨by norm_num,by decide⟩
private theorem ub506 : p 506≤8221 := upperStep ub505 (by decide) ⟨by norm_num,by decide⟩
private theorem ub507 : p 507≤8233 := upperStep ub506 (by decide) ⟨by norm_num,by decide⟩
private theorem ub508 : p 508≤8263 := upperStep ub507 (by decide) ⟨by norm_num,by decide⟩
private theorem ub509 : p 509≤8269 := upperStep ub508 (by decide) ⟨by norm_num,by decide⟩
private theorem ub510 : p 510≤8287 := upperStep ub509 (by decide) ⟨by norm_num,by decide⟩
private theorem ub511 : p 511≤8293 := upperStep ub510 (by decide) ⟨by norm_num,by decide⟩
private theorem ub512 : p 512≤8311 := upperStep ub511 (by decide) ⟨by norm_num,by decide⟩
private theorem ub513 : p 513≤8317 := upperStep ub512 (by decide) ⟨by norm_num,by decide⟩
private theorem ub514 : p 514≤8329 := upperStep ub513 (by decide) ⟨by norm_num,by decide⟩
private theorem ub515 : p 515≤8353 := upperStep ub514 (by decide) ⟨by norm_num,by decide⟩
private theorem ub516 : p 516≤8377 := upperStep ub515 (by decide) ⟨by norm_num,by decide⟩
private theorem ub517 : p 517≤8389 := upperStep ub516 (by decide) ⟨by norm_num,by decide⟩
private theorem ub518 : p 518≤8419 := upperStep ub517 (by decide) ⟨by norm_num,by decide⟩
private theorem ub519 : p 519≤8431 := upperStep ub518 (by decide) ⟨by norm_num,by decide⟩
private theorem ub520 : p 520≤8443 := upperStep ub519 (by decide) ⟨by norm_num,by decide⟩
private theorem ub521 : p 521≤8461 := upperStep ub520 (by decide) ⟨by norm_num,by decide⟩
private theorem ub522 : p 522≤8467 := upperStep ub521 (by decide) ⟨by norm_num,by decide⟩
private theorem ub523 : p 523≤8521 := upperStep ub522 (by decide) ⟨by norm_num,by decide⟩
private theorem ub524 : p 524≤8527 := upperStep ub523 (by decide) ⟨by norm_num,by decide⟩
private theorem ub525 : p 525≤8539 := upperStep ub524 (by decide) ⟨by norm_num,by decide⟩
private theorem ub526 : p 526≤8563 := upperStep ub525 (by decide) ⟨by norm_num,by decide⟩
private theorem ub527 : p 527≤8581 := upperStep ub526 (by decide) ⟨by norm_num,by decide⟩
private theorem ub528 : p 528≤8599 := upperStep ub527 (by decide) ⟨by norm_num,by decide⟩
private theorem ub529 : p 529≤8623 := upperStep ub528 (by decide) ⟨by norm_num,by decide⟩
private theorem ub530 : p 530≤8629 := upperStep ub529 (by decide) ⟨by norm_num,by decide⟩
private theorem ub531 : p 531≤8641 := upperStep ub530 (by decide) ⟨by norm_num,by decide⟩
private theorem ub532 : p 532≤8647 := upperStep ub531 (by decide) ⟨by norm_num,by decide⟩
private theorem ub533 : p 533≤8677 := upperStep ub532 (by decide) ⟨by norm_num,by decide⟩
private theorem ub534 : p 534≤8689 := upperStep ub533 (by decide) ⟨by norm_num,by decide⟩
private theorem ub535 : p 535≤8707 := upperStep ub534 (by decide) ⟨by norm_num,by decide⟩
private theorem ub536 : p 536≤8713 := upperStep ub535 (by decide) ⟨by norm_num,by decide⟩
private theorem ub537 : p 537≤8719 := upperStep ub536 (by decide) ⟨by norm_num,by decide⟩
private theorem ub538 : p 538≤8731 := upperStep ub537 (by decide) ⟨by norm_num,by decide⟩
private theorem ub539 : p 539≤8737 := upperStep ub538 (by decide) ⟨by norm_num,by decide⟩
private theorem ub540 : p 540≤8761 := upperStep ub539 (by decide) ⟨by norm_num,by decide⟩
private theorem ub541 : p 541≤8779 := upperStep ub540 (by decide) ⟨by norm_num,by decide⟩
private theorem ub542 : p 542≤8803 := upperStep ub541 (by decide) ⟨by norm_num,by decide⟩
private theorem ub543 : p 543≤8821 := upperStep ub542 (by decide) ⟨by norm_num,by decide⟩
private theorem ub544 : p 544≤8839 := upperStep ub543 (by decide) ⟨by norm_num,by decide⟩
private theorem ub545 : p 545≤8863 := upperStep ub544 (by decide) ⟨by norm_num,by decide⟩
private theorem ub546 : p 546≤8887 := upperStep ub545 (by decide) ⟨by norm_num,by decide⟩
private theorem ub547 : p 547≤8893 := upperStep ub546 (by decide) ⟨by norm_num,by decide⟩
private theorem ub548 : p 548≤8923 := upperStep ub547 (by decide) ⟨by norm_num,by decide⟩
private theorem ub549 : p 549≤8929 := upperStep ub548 (by decide) ⟨by norm_num,by decide⟩
private theorem ub550 : p 550≤8941 := upperStep ub549 (by decide) ⟨by norm_num,by decide⟩
private theorem ub551 : p 551≤8971 := upperStep ub550 (by decide) ⟨by norm_num,by decide⟩
private theorem ub552 : p 552≤9001 := upperStep ub551 (by decide) ⟨by norm_num,by decide⟩
private theorem ub553 : p 553≤9007 := upperStep ub552 (by decide) ⟨by norm_num,by decide⟩
private theorem ub554 : p 554≤9013 := upperStep ub553 (by decide) ⟨by norm_num,by decide⟩
private theorem ub555 : p 555≤9043 := upperStep ub554 (by decide) ⟨by norm_num,by decide⟩
private theorem ub556 : p 556≤9049 := upperStep ub555 (by decide) ⟨by norm_num,by decide⟩
private theorem ub557 : p 557≤9067 := upperStep ub556 (by decide) ⟨by norm_num,by decide⟩
private theorem ub558 : p 558≤9091 := upperStep ub557 (by decide) ⟨by norm_num,by decide⟩
private theorem ub559 : p 559≤9103 := upperStep ub558 (by decide) ⟨by norm_num,by decide⟩
private theorem ub560 : p 560≤9109 := upperStep ub559 (by decide) ⟨by norm_num,by decide⟩
private theorem ub561 : p 561≤9127 := upperStep ub560 (by decide) ⟨by norm_num,by decide⟩
private theorem ub562 : p 562≤9133 := upperStep ub561 (by decide) ⟨by norm_num,by decide⟩
private theorem ub563 : p 563≤9151 := upperStep ub562 (by decide) ⟨by norm_num,by decide⟩
private theorem ub564 : p 564≤9157 := upperStep ub563 (by decide) ⟨by norm_num,by decide⟩
private theorem ub565 : p 565≤9181 := upperStep ub564 (by decide) ⟨by norm_num,by decide⟩
private theorem ub566 : p 566≤9187 := upperStep ub565 (by decide) ⟨by norm_num,by decide⟩
private theorem ub567 : p 567≤9199 := upperStep ub566 (by decide) ⟨by norm_num,by decide⟩
private theorem ub568 : p 568≤9241 := upperStep ub567 (by decide) ⟨by norm_num,by decide⟩
private theorem ub569 : p 569≤9277 := upperStep ub568 (by decide) ⟨by norm_num,by decide⟩
private theorem ub570 : p 570≤9283 := upperStep ub569 (by decide) ⟨by norm_num,by decide⟩
private theorem ub571 : p 571≤9319 := upperStep ub570 (by decide) ⟨by norm_num,by decide⟩
private theorem ub572 : p 572≤9337 := upperStep ub571 (by decide) ⟨by norm_num,by decide⟩
private theorem ub573 : p 573≤9343 := upperStep ub572 (by decide) ⟨by norm_num,by decide⟩
private theorem ub574 : p 574≤9349 := upperStep ub573 (by decide) ⟨by norm_num,by decide⟩
private theorem ub575 : p 575≤9391 := upperStep ub574 (by decide) ⟨by norm_num,by decide⟩
private theorem ub576 : p 576≤9397 := upperStep ub575 (by decide) ⟨by norm_num,by decide⟩
private theorem ub577 : p 577≤9403 := upperStep ub576 (by decide) ⟨by norm_num,by decide⟩
private theorem ub578 : p 578≤9421 := upperStep ub577 (by decide) ⟨by norm_num,by decide⟩
private theorem ub579 : p 579≤9433 := upperStep ub578 (by decide) ⟨by norm_num,by decide⟩
private theorem ub580 : p 580≤9439 := upperStep ub579 (by decide) ⟨by norm_num,by decide⟩
private theorem ub581 : p 581≤9463 := upperStep ub580 (by decide) ⟨by norm_num,by decide⟩
private theorem ub582 : p 582≤9511 := upperStep ub581 (by decide) ⟨by norm_num,by decide⟩
private theorem ub583 : p 583≤9547 := upperStep ub582 (by decide) ⟨by norm_num,by decide⟩
private theorem ub584 : p 584≤9601 := upperStep ub583 (by decide) ⟨by norm_num,by decide⟩
private theorem ub585 : p 585≤9613 := upperStep ub584 (by decide) ⟨by norm_num,by decide⟩
private theorem ub586 : p 586≤9619 := upperStep ub585 (by decide) ⟨by norm_num,by decide⟩
private theorem ub587 : p 587≤9631 := upperStep ub586 (by decide) ⟨by norm_num,by decide⟩
private theorem ub588 : p 588≤9643 := upperStep ub587 (by decide) ⟨by norm_num,by decide⟩
private theorem ub589 : p 589≤9649 := upperStep ub588 (by decide) ⟨by norm_num,by decide⟩
private theorem ub590 : p 590≤9661 := upperStep ub589 (by decide) ⟨by norm_num,by decide⟩
private theorem ub591 : p 591≤9679 := upperStep ub590 (by decide) ⟨by norm_num,by decide⟩
private theorem ub592 : p 592≤9697 := upperStep ub591 (by decide) ⟨by norm_num,by decide⟩
private theorem ub593 : p 593≤9721 := upperStep ub592 (by decide) ⟨by norm_num,by decide⟩
private theorem ub594 : p 594≤9733 := upperStep ub593 (by decide) ⟨by norm_num,by decide⟩
private theorem ub595 : p 595≤9739 := upperStep ub594 (by decide) ⟨by norm_num,by decide⟩
private theorem ub596 : p 596≤9769 := upperStep ub595 (by decide) ⟨by norm_num,by decide⟩
private theorem ub597 : p 597≤9781 := upperStep ub596 (by decide) ⟨by norm_num,by decide⟩
private theorem ub598 : p 598≤9787 := upperStep ub597 (by decide) ⟨by norm_num,by decide⟩
private theorem ub599 : p 599≤9811 := upperStep ub598 (by decide) ⟨by norm_num,by decide⟩
private theorem ub600 : p 600≤9817 := upperStep ub599 (by decide) ⟨by norm_num,by decide⟩
private theorem ub601 : p 601≤9829 := upperStep ub600 (by decide) ⟨by norm_num,by decide⟩
private theorem ub602 : p 602≤9859 := upperStep ub601 (by decide) ⟨by norm_num,by decide⟩
private theorem ub603 : p 603≤9871 := upperStep ub602 (by decide) ⟨by norm_num,by decide⟩
private theorem ub604 : p 604≤9883 := upperStep ub603 (by decide) ⟨by norm_num,by decide⟩
private theorem ub605 : p 605≤9901 := upperStep ub604 (by decide) ⟨by norm_num,by decide⟩
private theorem ub606 : p 606≤9907 := upperStep ub605 (by decide) ⟨by norm_num,by decide⟩
private theorem ub607 : p 607≤9931 := upperStep ub606 (by decide) ⟨by norm_num,by decide⟩
private theorem ub608 : p 608≤9949 := upperStep ub607 (by decide) ⟨by norm_num,by decide⟩
private theorem ub609 : p 609≤9967 := upperStep ub608 (by decide) ⟨by norm_num,by decide⟩
private theorem ub610 : p 610≤9973 := upperStep ub609 (by decide) ⟨by norm_num,by decide⟩
private theorem ub611 : p 611≤10009 := upperStep ub610 (by decide) ⟨by norm_num,by decide⟩
private theorem ub612 : p 612≤10039 := upperStep ub611 (by decide) ⟨by norm_num,by decide⟩
private theorem ub613 : p 613≤10069 := upperStep ub612 (by decide) ⟨by norm_num,by decide⟩
private theorem ub614 : p 614≤10093 := upperStep ub613 (by decide) ⟨by norm_num,by decide⟩
private theorem ub615 : p 615≤10099 := upperStep ub614 (by decide) ⟨by norm_num,by decide⟩
private theorem ub616 : p 616≤10111 := upperStep ub615 (by decide) ⟨by norm_num,by decide⟩
private theorem ub617 : p 617≤10141 := upperStep ub616 (by decide) ⟨by norm_num,by decide⟩
private theorem ub618 : p 618≤10159 := upperStep ub617 (by decide) ⟨by norm_num,by decide⟩
private theorem ub619 : p 619≤10177 := upperStep ub618 (by decide) ⟨by norm_num,by decide⟩
private theorem ub620 : p 620≤10243 := upperStep ub619 (by decide) ⟨by norm_num,by decide⟩
private theorem ub621 : p 621≤10267 := upperStep ub620 (by decide) ⟨by norm_num,by decide⟩
private theorem ub622 : p 622≤10273 := upperStep ub621 (by decide) ⟨by norm_num,by decide⟩
private theorem ub623 : p 623≤10303 := upperStep ub622 (by decide) ⟨by norm_num,by decide⟩
private theorem ub624 : p 624≤10321 := upperStep ub623 (by decide) ⟨by norm_num,by decide⟩
private theorem ub625 : p 625≤10333 := upperStep ub624 (by decide) ⟨by norm_num,by decide⟩
private theorem ub626 : p 626≤10357 := upperStep ub625 (by decide) ⟨by norm_num,by decide⟩
private theorem ub627 : p 627≤10369 := upperStep ub626 (by decide) ⟨by norm_num,by decide⟩
private theorem ub628 : p 628≤10399 := upperStep ub627 (by decide) ⟨by norm_num,by decide⟩
private theorem ub629 : p 629≤10429 := upperStep ub628 (by decide) ⟨by norm_num,by decide⟩
private theorem ub630 : p 630≤10453 := upperStep ub629 (by decide) ⟨by norm_num,by decide⟩
private theorem ub631 : p 631≤10459 := upperStep ub630 (by decide) ⟨by norm_num,by decide⟩
private theorem ub632 : p 632≤10477 := upperStep ub631 (by decide) ⟨by norm_num,by decide⟩
private theorem ub633 : p 633≤10501 := upperStep ub632 (by decide) ⟨by norm_num,by decide⟩
private theorem ub634 : p 634≤10513 := upperStep ub633 (by decide) ⟨by norm_num,by decide⟩
private theorem ub635 : p 635≤10531 := upperStep ub634 (by decide) ⟨by norm_num,by decide⟩
private theorem ub636 : p 636≤10567 := upperStep ub635 (by decide) ⟨by norm_num,by decide⟩
private theorem ub637 : p 637≤10597 := upperStep ub636 (by decide) ⟨by norm_num,by decide⟩
private theorem ub638 : p 638≤10627 := upperStep ub637 (by decide) ⟨by norm_num,by decide⟩
private theorem ub639 : p 639≤10639 := upperStep ub638 (by decide) ⟨by norm_num,by decide⟩
private theorem ub640 : p 640≤10651 := upperStep ub639 (by decide) ⟨by norm_num,by decide⟩
private theorem ub641 : p 641≤10657 := upperStep ub640 (by decide) ⟨by norm_num,by decide⟩
private theorem ub642 : p 642≤10663 := upperStep ub641 (by decide) ⟨by norm_num,by decide⟩
private theorem ub643 : p 643≤10687 := upperStep ub642 (by decide) ⟨by norm_num,by decide⟩
private theorem ub644 : p 644≤10711 := upperStep ub643 (by decide) ⟨by norm_num,by decide⟩
private theorem ub645 : p 645≤10723 := upperStep ub644 (by decide) ⟨by norm_num,by decide⟩
private theorem ub646 : p 646≤10729 := upperStep ub645 (by decide) ⟨by norm_num,by decide⟩
private theorem ub647 : p 647≤10753 := upperStep ub646 (by decide) ⟨by norm_num,by decide⟩
private theorem ub648 : p 648≤10771 := upperStep ub647 (by decide) ⟨by norm_num,by decide⟩
private theorem ub649 : p 649≤10789 := upperStep ub648 (by decide) ⟨by norm_num,by decide⟩
private theorem ub650 : p 650≤10831 := upperStep ub649 (by decide) ⟨by norm_num,by decide⟩
private theorem ub651 : p 651≤10837 := upperStep ub650 (by decide) ⟨by norm_num,by decide⟩
private theorem ub652 : p 652≤10861 := upperStep ub651 (by decide) ⟨by norm_num,by decide⟩
private theorem ub653 : p 653≤10867 := upperStep ub652 (by decide) ⟨by norm_num,by decide⟩
private theorem ub654 : p 654≤10891 := upperStep ub653 (by decide) ⟨by norm_num,by decide⟩
private theorem ub655 : p 655≤10903 := upperStep ub654 (by decide) ⟨by norm_num,by decide⟩
private theorem ub656 : p 656≤10909 := upperStep ub655 (by decide) ⟨by norm_num,by decide⟩
private theorem ub657 : p 657≤10939 := upperStep ub656 (by decide) ⟨by norm_num,by decide⟩
private theorem ub658 : p 658≤10957 := upperStep ub657 (by decide) ⟨by norm_num,by decide⟩
private theorem ub659 : p 659≤10987 := upperStep ub658 (by decide) ⟨by norm_num,by decide⟩
private theorem ub660 : p 660≤10993 := upperStep ub659 (by decide) ⟨by norm_num,by decide⟩
private theorem ub661 : p 661≤11047 := upperStep ub660 (by decide) ⟨by norm_num,by decide⟩
private theorem ub662 : p 662≤11059 := upperStep ub661 (by decide) ⟨by norm_num,by decide⟩
private theorem ub663 : p 663≤11071 := upperStep ub662 (by decide) ⟨by norm_num,by decide⟩
private theorem ub664 : p 664≤11083 := upperStep ub663 (by decide) ⟨by norm_num,by decide⟩
private theorem ub665 : p 665≤11113 := upperStep ub664 (by decide) ⟨by norm_num,by decide⟩
private theorem ub666 : p 666≤11119 := upperStep ub665 (by decide) ⟨by norm_num,by decide⟩
private theorem ub667 : p 667≤11131 := upperStep ub666 (by decide) ⟨by norm_num,by decide⟩
private theorem ub668 : p 668≤11149 := upperStep ub667 (by decide) ⟨by norm_num,by decide⟩
private theorem ub669 : p 669≤11161 := upperStep ub668 (by decide) ⟨by norm_num,by decide⟩
private theorem ub670 : p 670≤11173 := upperStep ub669 (by decide) ⟨by norm_num,by decide⟩
private theorem ub671 : p 671≤11197 := upperStep ub670 (by decide) ⟨by norm_num,by decide⟩
private theorem ub672 : p 672≤11239 := upperStep ub671 (by decide) ⟨by norm_num,by decide⟩
private theorem ub673 : p 673≤11251 := upperStep ub672 (by decide) ⟨by norm_num,by decide⟩
private theorem ub674 : p 674≤11257 := upperStep ub673 (by decide) ⟨by norm_num,by decide⟩
private theorem ub675 : p 675≤11287 := upperStep ub674 (by decide) ⟨by norm_num,by decide⟩
private theorem ub676 : p 676≤11299 := upperStep ub675 (by decide) ⟨by norm_num,by decide⟩
private theorem ub677 : p 677≤11311 := upperStep ub676 (by decide) ⟨by norm_num,by decide⟩
private theorem ub678 : p 678≤11317 := upperStep ub677 (by decide) ⟨by norm_num,by decide⟩
private theorem ub679 : p 679≤11329 := upperStep ub678 (by decide) ⟨by norm_num,by decide⟩
private theorem ub680 : p 680≤11353 := upperStep ub679 (by decide) ⟨by norm_num,by decide⟩
private theorem ub681 : p 681≤11383 := upperStep ub680 (by decide) ⟨by norm_num,by decide⟩
private theorem ub682 : p 682≤11437 := upperStep ub681 (by decide) ⟨by norm_num,by decide⟩
private theorem ub683 : p 683≤11443 := upperStep ub682 (by decide) ⟨by norm_num,by decide⟩
private theorem ub684 : p 684≤11467 := upperStep ub683 (by decide) ⟨by norm_num,by decide⟩
private theorem ub685 : p 685≤11491 := upperStep ub684 (by decide) ⟨by norm_num,by decide⟩
private theorem ub686 : p 686≤11497 := upperStep ub685 (by decide) ⟨by norm_num,by decide⟩
private theorem ub687 : p 687≤11503 := upperStep ub686 (by decide) ⟨by norm_num,by decide⟩
private theorem ub688 : p 688≤11527 := upperStep ub687 (by decide) ⟨by norm_num,by decide⟩
private theorem ub689 : p 689≤11551 := upperStep ub688 (by decide) ⟨by norm_num,by decide⟩
private theorem ub690 : p 690≤11587 := upperStep ub689 (by decide) ⟨by norm_num,by decide⟩
private theorem ub691 : p 691≤11593 := upperStep ub690 (by decide) ⟨by norm_num,by decide⟩
private theorem ub692 : p 692≤11617 := upperStep ub691 (by decide) ⟨by norm_num,by decide⟩
private theorem ub693 : p 693≤11677 := upperStep ub692 (by decide) ⟨by norm_num,by decide⟩
private theorem ub694 : p 694≤11689 := upperStep ub693 (by decide) ⟨by norm_num,by decide⟩
private theorem ub695 : p 695≤11701 := upperStep ub694 (by decide) ⟨by norm_num,by decide⟩
private theorem ub696 : p 696≤11719 := upperStep ub695 (by decide) ⟨by norm_num,by decide⟩
private theorem ub697 : p 697≤11731 := upperStep ub696 (by decide) ⟨by norm_num,by decide⟩
private theorem ub698 : p 698≤11743 := upperStep ub697 (by decide) ⟨by norm_num,by decide⟩
private theorem ub699 : p 699≤11779 := upperStep ub698 (by decide) ⟨by norm_num,by decide⟩
private theorem ub700 : p 700≤11821 := upperStep ub699 (by decide) ⟨by norm_num,by decide⟩
private theorem ub701 : p 701≤11827 := upperStep ub700 (by decide) ⟨by norm_num,by decide⟩
private theorem ub702 : p 702≤11833 := upperStep ub701 (by decide) ⟨by norm_num,by decide⟩
private theorem ub703 : p 703≤11839 := upperStep ub702 (by decide) ⟨by norm_num,by decide⟩
private theorem ub704 : p 704≤11863 := upperStep ub703 (by decide) ⟨by norm_num,by decide⟩
private theorem ub705 : p 705≤11887 := upperStep ub704 (by decide) ⟨by norm_num,by decide⟩
private theorem ub706 : p 706≤11923 := upperStep ub705 (by decide) ⟨by norm_num,by decide⟩
private theorem ub707 : p 707≤11941 := upperStep ub706 (by decide) ⟨by norm_num,by decide⟩
private theorem ub708 : p 708≤11953 := upperStep ub707 (by decide) ⟨by norm_num,by decide⟩
private theorem ub709 : p 709≤11959 := upperStep ub708 (by decide) ⟨by norm_num,by decide⟩
private theorem ub710 : p 710≤11971 := upperStep ub709 (by decide) ⟨by norm_num,by decide⟩
private theorem ub711 : p 711≤12007 := upperStep ub710 (by decide) ⟨by norm_num,by decide⟩
private theorem ub712 : p 712≤12037 := upperStep ub711 (by decide) ⟨by norm_num,by decide⟩
private theorem ub713 : p 713≤12043 := upperStep ub712 (by decide) ⟨by norm_num,by decide⟩
private theorem ub714 : p 714≤12049 := upperStep ub713 (by decide) ⟨by norm_num,by decide⟩
private theorem ub715 : p 715≤12073 := upperStep ub714 (by decide) ⟨by norm_num,by decide⟩
private theorem ub716 : p 716≤12097 := upperStep ub715 (by decide) ⟨by norm_num,by decide⟩
private theorem ub717 : p 717≤12109 := upperStep ub716 (by decide) ⟨by norm_num,by decide⟩
private theorem ub718 : p 718≤12157 := upperStep ub717 (by decide) ⟨by norm_num,by decide⟩
private theorem ub719 : p 719≤12163 := upperStep ub718 (by decide) ⟨by norm_num,by decide⟩
private theorem ub720 : p 720≤12211 := upperStep ub719 (by decide) ⟨by norm_num,by decide⟩
private theorem ub721 : p 721≤12241 := upperStep ub720 (by decide) ⟨by norm_num,by decide⟩
private theorem ub722 : p 722≤12253 := upperStep ub721 (by decide) ⟨by norm_num,by decide⟩
private theorem ub723 : p 723≤12277 := upperStep ub722 (by decide) ⟨by norm_num,by decide⟩
private theorem ub724 : p 724≤12289 := upperStep ub723 (by decide) ⟨by norm_num,by decide⟩
private theorem ub725 : p 725≤12301 := upperStep ub724 (by decide) ⟨by norm_num,by decide⟩
private theorem ub726 : p 726≤12343 := upperStep ub725 (by decide) ⟨by norm_num,by decide⟩
private theorem ub727 : p 727≤12373 := upperStep ub726 (by decide) ⟨by norm_num,by decide⟩
private theorem ub728 : p 728≤12379 := upperStep ub727 (by decide) ⟨by norm_num,by decide⟩
private theorem ub729 : p 729≤12391 := upperStep ub728 (by decide) ⟨by norm_num,by decide⟩
private theorem ub730 : p 730≤12409 := upperStep ub729 (by decide) ⟨by norm_num,by decide⟩
private theorem ub731 : p 731≤12421 := upperStep ub730 (by decide) ⟨by norm_num,by decide⟩
private theorem ub732 : p 732≤12433 := upperStep ub731 (by decide) ⟨by norm_num,by decide⟩
private theorem ub733 : p 733≤12451 := upperStep ub732 (by decide) ⟨by norm_num,by decide⟩
private theorem ub734 : p 734≤12457 := upperStep ub733 (by decide) ⟨by norm_num,by decide⟩
private theorem ub735 : p 735≤12487 := upperStep ub734 (by decide) ⟨by norm_num,by decide⟩
private theorem ub736 : p 736≤12511 := upperStep ub735 (by decide) ⟨by norm_num,by decide⟩
private theorem ub737 : p 737≤12517 := upperStep ub736 (by decide) ⟨by norm_num,by decide⟩
private theorem ub738 : p 738≤12541 := upperStep ub737 (by decide) ⟨by norm_num,by decide⟩
private theorem ub739 : p 739≤12547 := upperStep ub738 (by decide) ⟨by norm_num,by decide⟩
private theorem ub740 : p 740≤12553 := upperStep ub739 (by decide) ⟨by norm_num,by decide⟩
private theorem ub741 : p 741≤12577 := upperStep ub740 (by decide) ⟨by norm_num,by decide⟩
private theorem ub742 : p 742≤12583 := upperStep ub741 (by decide) ⟨by norm_num,by decide⟩
private theorem ub743 : p 743≤12589 := upperStep ub742 (by decide) ⟨by norm_num,by decide⟩
private theorem ub744 : p 744≤12601 := upperStep ub743 (by decide) ⟨by norm_num,by decide⟩
private theorem ub745 : p 745≤12613 := upperStep ub744 (by decide) ⟨by norm_num,by decide⟩
private theorem ub746 : p 746≤12619 := upperStep ub745 (by decide) ⟨by norm_num,by decide⟩
private theorem ub747 : p 747≤12637 := upperStep ub746 (by decide) ⟨by norm_num,by decide⟩
private theorem ub748 : p 748≤12697 := upperStep ub747 (by decide) ⟨by norm_num,by decide⟩
private theorem ub749 : p 749≤12703 := upperStep ub748 (by decide) ⟨by norm_num,by decide⟩
private theorem ub750 : p 750≤12721 := upperStep ub749 (by decide) ⟨by norm_num,by decide⟩
private theorem ub751 : p 751≤12739 := upperStep ub750 (by decide) ⟨by norm_num,by decide⟩
private theorem ub752 : p 752≤12757 := upperStep ub751 (by decide) ⟨by norm_num,by decide⟩
private theorem ub753 : p 753≤12763 := upperStep ub752 (by decide) ⟨by norm_num,by decide⟩
private theorem ub754 : p 754≤12781 := upperStep ub753 (by decide) ⟨by norm_num,by decide⟩
private theorem ub755 : p 755≤12799 := upperStep ub754 (by decide) ⟨by norm_num,by decide⟩
private theorem ub756 : p 756≤12823 := upperStep ub755 (by decide) ⟨by norm_num,by decide⟩
private theorem ub757 : p 757≤12829 := upperStep ub756 (by decide) ⟨by norm_num,by decide⟩
private theorem ub758 : p 758≤12841 := upperStep ub757 (by decide) ⟨by norm_num,by decide⟩
private theorem ub759 : p 759≤12853 := upperStep ub758 (by decide) ⟨by norm_num,by decide⟩
private theorem ub760 : p 760≤12889 := upperStep ub759 (by decide) ⟨by norm_num,by decide⟩
private theorem ub761 : p 761≤12907 := upperStep ub760 (by decide) ⟨by norm_num,by decide⟩
private theorem ub762 : p 762≤12919 := upperStep ub761 (by decide) ⟨by norm_num,by decide⟩
private theorem ub763 : p 763≤12967 := upperStep ub762 (by decide) ⟨by norm_num,by decide⟩
private theorem ub764 : p 764≤12973 := upperStep ub763 (by decide) ⟨by norm_num,by decide⟩
private theorem ub765 : p 765≤12979 := upperStep ub764 (by decide) ⟨by norm_num,by decide⟩
private theorem ub766 : p 766≤13003 := upperStep ub765 (by decide) ⟨by norm_num,by decide⟩
private theorem ub767 : p 767≤13009 := upperStep ub766 (by decide) ⟨by norm_num,by decide⟩
private theorem ub768 : p 768≤13033 := upperStep ub767 (by decide) ⟨by norm_num,by decide⟩
private theorem ub769 : p 769≤13063 := upperStep ub768 (by decide) ⟨by norm_num,by decide⟩
private theorem ub770 : p 770≤13093 := upperStep ub769 (by decide) ⟨by norm_num,by decide⟩
private theorem ub771 : p 771≤13099 := upperStep ub770 (by decide) ⟨by norm_num,by decide⟩
private theorem ub772 : p 772≤13147 := upperStep ub771 (by decide) ⟨by norm_num,by decide⟩
private theorem ub773 : p 773≤13159 := upperStep ub772 (by decide) ⟨by norm_num,by decide⟩
private theorem ub774 : p 774≤13171 := upperStep ub773 (by decide) ⟨by norm_num,by decide⟩
private theorem ub775 : p 775≤13177 := upperStep ub774 (by decide) ⟨by norm_num,by decide⟩
private theorem ub776 : p 776≤13183 := upperStep ub775 (by decide) ⟨by norm_num,by decide⟩
private theorem ub777 : p 777≤13219 := upperStep ub776 (by decide) ⟨by norm_num,by decide⟩
private theorem ub778 : p 778≤13249 := upperStep ub777 (by decide) ⟨by norm_num,by decide⟩
private theorem ub779 : p 779≤13267 := upperStep ub778 (by decide) ⟨by norm_num,by decide⟩
private theorem ub780 : p 780≤13291 := upperStep ub779 (by decide) ⟨by norm_num,by decide⟩
private theorem ub781 : p 781≤13297 := upperStep ub780 (by decide) ⟨by norm_num,by decide⟩
private theorem ub782 : p 782≤13309 := upperStep ub781 (by decide) ⟨by norm_num,by decide⟩
private theorem ub783 : p 783≤13327 := upperStep ub782 (by decide) ⟨by norm_num,by decide⟩
private theorem ub784 : p 784≤13339 := upperStep ub783 (by decide) ⟨by norm_num,by decide⟩
private theorem ub785 : p 785≤13381 := upperStep ub784 (by decide) ⟨by norm_num,by decide⟩
private theorem ub786 : p 786≤13399 := upperStep ub785 (by decide) ⟨by norm_num,by decide⟩
private theorem ub787 : p 787≤13411 := upperStep ub786 (by decide) ⟨by norm_num,by decide⟩
private theorem ub788 : p 788≤13417 := upperStep ub787 (by decide) ⟨by norm_num,by decide⟩
private theorem ub789 : p 789≤13441 := upperStep ub788 (by decide) ⟨by norm_num,by decide⟩
private theorem ub790 : p 790≤13477 := upperStep ub789 (by decide) ⟨by norm_num,by decide⟩
private theorem ub791 : p 791≤13513 := upperStep ub790 (by decide) ⟨by norm_num,by decide⟩
private theorem ub792 : p 792≤13537 := upperStep ub791 (by decide) ⟨by norm_num,by decide⟩
private theorem ub793 : p 793≤13567 := upperStep ub792 (by decide) ⟨by norm_num,by decide⟩
private theorem ub794 : p 794≤13591 := upperStep ub793 (by decide) ⟨by norm_num,by decide⟩
private theorem ub795 : p 795≤13597 := upperStep ub794 (by decide) ⟨by norm_num,by decide⟩
private theorem ub796 : p 796≤13627 := upperStep ub795 (by decide) ⟨by norm_num,by decide⟩
private theorem ub797 : p 797≤13633 := upperStep ub796 (by decide) ⟨by norm_num,by decide⟩
private theorem ub798 : p 798≤13669 := upperStep ub797 (by decide) ⟨by norm_num,by decide⟩
private theorem ub799 : p 799≤13681 := upperStep ub798 (by decide) ⟨by norm_num,by decide⟩
private theorem ub800 : p 800≤13687 := upperStep ub799 (by decide) ⟨by norm_num,by decide⟩
private theorem ub801 : p 801≤13693 := upperStep ub800 (by decide) ⟨by norm_num,by decide⟩
private theorem ub802 : p 802≤13711 := upperStep ub801 (by decide) ⟨by norm_num,by decide⟩
private theorem ub803 : p 803≤13723 := upperStep ub802 (by decide) ⟨by norm_num,by decide⟩
private theorem ub804 : p 804≤13729 := upperStep ub803 (by decide) ⟨by norm_num,by decide⟩
private theorem ub805 : p 805≤13759 := upperStep ub804 (by decide) ⟨by norm_num,by decide⟩
private theorem ub806 : p 806≤13789 := upperStep ub805 (by decide) ⟨by norm_num,by decide⟩
private theorem ub807 : p 807≤13807 := upperStep ub806 (by decide) ⟨by norm_num,by decide⟩
private theorem ub808 : p 808≤13831 := upperStep ub807 (by decide) ⟨by norm_num,by decide⟩
private theorem ub809 : p 809≤13873 := upperStep ub808 (by decide) ⟨by norm_num,by decide⟩
private theorem ub810 : p 810≤13879 := upperStep ub809 (by decide) ⟨by norm_num,by decide⟩
private theorem ub811 : p 811≤13903 := upperStep ub810 (by decide) ⟨by norm_num,by decide⟩
private theorem ub812 : p 812≤13921 := upperStep ub811 (by decide) ⟨by norm_num,by decide⟩
private theorem ub813 : p 813≤13933 := upperStep ub812 (by decide) ⟨by norm_num,by decide⟩
private theorem ub814 : p 814≤13963 := upperStep ub813 (by decide) ⟨by norm_num,by decide⟩
private theorem ub815 : p 815≤13999 := upperStep ub814 (by decide) ⟨by norm_num,by decide⟩
private theorem ub816 : p 816≤14011 := upperStep ub815 (by decide) ⟨by norm_num,by decide⟩
private theorem ub817 : p 817≤14029 := upperStep ub816 (by decide) ⟨by norm_num,by decide⟩
private theorem ub818 : p 818≤14071 := upperStep ub817 (by decide) ⟨by norm_num,by decide⟩
private theorem ub819 : p 819≤14083 := upperStep ub818 (by decide) ⟨by norm_num,by decide⟩
private theorem ub820 : p 820≤14107 := upperStep ub819 (by decide) ⟨by norm_num,by decide⟩
private theorem ub821 : p 821≤14143 := upperStep ub820 (by decide) ⟨by norm_num,by decide⟩
private theorem ub822 : p 822≤14149 := upperStep ub821 (by decide) ⟨by norm_num,by decide⟩
private theorem ub823 : p 823≤14173 := upperStep ub822 (by decide) ⟨by norm_num,by decide⟩
private theorem ub824 : p 824≤14197 := upperStep ub823 (by decide) ⟨by norm_num,by decide⟩
private theorem ub825 : p 825≤14221 := upperStep ub824 (by decide) ⟨by norm_num,by decide⟩
private theorem ub826 : p 826≤14251 := upperStep ub825 (by decide) ⟨by norm_num,by decide⟩
private theorem ub827 : p 827≤14281 := upperStep ub826 (by decide) ⟨by norm_num,by decide⟩
private theorem ub828 : p 828≤14293 := upperStep ub827 (by decide) ⟨by norm_num,by decide⟩
private theorem ub829 : p 829≤14323 := upperStep ub828 (by decide) ⟨by norm_num,by decide⟩
private theorem ub830 : p 830≤14341 := upperStep ub829 (by decide) ⟨by norm_num,by decide⟩
private theorem ub831 : p 831≤14347 := upperStep ub830 (by decide) ⟨by norm_num,by decide⟩
private theorem ub832 : p 832≤14389 := upperStep ub831 (by decide) ⟨by norm_num,by decide⟩
private theorem ub833 : p 833≤14401 := upperStep ub832 (by decide) ⟨by norm_num,by decide⟩
private theorem ub834 : p 834≤14407 := upperStep ub833 (by decide) ⟨by norm_num,by decide⟩
private theorem ub835 : p 835≤14419 := upperStep ub834 (by decide) ⟨by norm_num,by decide⟩
private theorem ub836 : p 836≤14431 := upperStep ub835 (by decide) ⟨by norm_num,by decide⟩
private theorem ub837 : p 837≤14437 := upperStep ub836 (by decide) ⟨by norm_num,by decide⟩
private theorem ub838 : p 838≤14449 := upperStep ub837 (by decide) ⟨by norm_num,by decide⟩
private theorem ub839 : p 839≤14461 := upperStep ub838 (by decide) ⟨by norm_num,by decide⟩
private theorem ub840 : p 840≤14479 := upperStep ub839 (by decide) ⟨by norm_num,by decide⟩
private theorem ub841 : p 841≤14503 := upperStep ub840 (by decide) ⟨by norm_num,by decide⟩
private theorem ub842 : p 842≤14533 := upperStep ub841 (by decide) ⟨by norm_num,by decide⟩
private theorem ub843 : p 843≤14551 := upperStep ub842 (by decide) ⟨by norm_num,by decide⟩
private theorem ub844 : p 844≤14557 := upperStep ub843 (by decide) ⟨by norm_num,by decide⟩
private theorem ub845 : p 845≤14563 := upperStep ub844 (by decide) ⟨by norm_num,by decide⟩
private theorem ub846 : p 846≤14593 := upperStep ub845 (by decide) ⟨by norm_num,by decide⟩
private theorem ub847 : p 847≤14629 := upperStep ub846 (by decide) ⟨by norm_num,by decide⟩
private theorem ub848 : p 848≤14653 := upperStep ub847 (by decide) ⟨by norm_num,by decide⟩
private theorem ub849 : p 849≤14683 := upperStep ub848 (by decide) ⟨by norm_num,by decide⟩
private theorem ub850 : p 850≤14713 := upperStep ub849 (by decide) ⟨by norm_num,by decide⟩
private theorem ub851 : p 851≤14731 := upperStep ub850 (by decide) ⟨by norm_num,by decide⟩
private theorem ub852 : p 852≤14737 := upperStep ub851 (by decide) ⟨by norm_num,by decide⟩
private theorem ub853 : p 853≤14767 := upperStep ub852 (by decide) ⟨by norm_num,by decide⟩
private theorem ub854 : p 854≤14779 := upperStep ub853 (by decide) ⟨by norm_num,by decide⟩
private theorem ub855 : p 855≤14797 := upperStep ub854 (by decide) ⟨by norm_num,by decide⟩
private theorem ub856 : p 856≤14821 := upperStep ub855 (by decide) ⟨by norm_num,by decide⟩
private theorem ub857 : p 857≤14827 := upperStep ub856 (by decide) ⟨by norm_num,by decide⟩
private theorem ub858 : p 858≤14851 := upperStep ub857 (by decide) ⟨by norm_num,by decide⟩
private theorem ub859 : p 859≤14869 := upperStep ub858 (by decide) ⟨by norm_num,by decide⟩
private theorem ub860 : p 860≤14887 := upperStep ub859 (by decide) ⟨by norm_num,by decide⟩
private theorem ub861 : p 861≤14923 := upperStep ub860 (by decide) ⟨by norm_num,by decide⟩
private theorem ub862 : p 862≤14929 := upperStep ub861 (by decide) ⟨by norm_num,by decide⟩
private theorem ub863 : p 863≤14947 := upperStep ub862 (by decide) ⟨by norm_num,by decide⟩
private theorem ub864 : p 864≤14983 := upperStep ub863 (by decide) ⟨by norm_num,by decide⟩
private theorem ub865 : p 865≤15013 := upperStep ub864 (by decide) ⟨by norm_num,by decide⟩
private theorem ub866 : p 866≤15031 := upperStep ub865 (by decide) ⟨by norm_num,by decide⟩
private theorem ub867 : p 867≤15061 := upperStep ub866 (by decide) ⟨by norm_num,by decide⟩
private theorem ub868 : p 868≤15073 := upperStep ub867 (by decide) ⟨by norm_num,by decide⟩
private theorem ub869 : p 869≤15091 := upperStep ub868 (by decide) ⟨by norm_num,by decide⟩
private theorem ub870 : p 870≤15121 := upperStep ub869 (by decide) ⟨by norm_num,by decide⟩
private theorem ub871 : p 871≤15139 := upperStep ub870 (by decide) ⟨by norm_num,by decide⟩
private theorem ub872 : p 872≤15187 := upperStep ub871 (by decide) ⟨by norm_num,by decide⟩
private theorem ub873 : p 873≤15193 := upperStep ub872 (by decide) ⟨by norm_num,by decide⟩
private theorem ub874 : p 874≤15199 := upperStep ub873 (by decide) ⟨by norm_num,by decide⟩
private theorem ub875 : p 875≤15217 := upperStep ub874 (by decide) ⟨by norm_num,by decide⟩
private theorem ub876 : p 876≤15241 := upperStep ub875 (by decide) ⟨by norm_num,by decide⟩
private theorem ub877 : p 877≤15259 := upperStep ub876 (by decide) ⟨by norm_num,by decide⟩
private theorem ub878 : p 878≤15271 := upperStep ub877 (by decide) ⟨by norm_num,by decide⟩
private theorem ub879 : p 879≤15277 := upperStep ub878 (by decide) ⟨by norm_num,by decide⟩
private theorem ub880 : p 880≤15289 := upperStep ub879 (by decide) ⟨by norm_num,by decide⟩
private theorem ub881 : p 881≤15307 := upperStep ub880 (by decide) ⟨by norm_num,by decide⟩
private theorem ub882 : p 882≤15313 := upperStep ub881 (by decide) ⟨by norm_num,by decide⟩
private theorem ub883 : p 883≤15319 := upperStep ub882 (by decide) ⟨by norm_num,by decide⟩
private theorem ub884 : p 884≤15331 := upperStep ub883 (by decide) ⟨by norm_num,by decide⟩
private theorem ub885 : p 885≤15349 := upperStep ub884 (by decide) ⟨by norm_num,by decide⟩
private theorem ub886 : p 886≤15361 := upperStep ub885 (by decide) ⟨by norm_num,by decide⟩
private theorem ub887 : p 887≤15373 := upperStep ub886 (by decide) ⟨by norm_num,by decide⟩
private theorem ub888 : p 888≤15391 := upperStep ub887 (by decide) ⟨by norm_num,by decide⟩
private theorem ub889 : p 889≤15427 := upperStep ub888 (by decide) ⟨by norm_num,by decide⟩
private theorem ub890 : p 890≤15439 := upperStep ub889 (by decide) ⟨by norm_num,by decide⟩
private theorem ub891 : p 891≤15451 := upperStep ub890 (by decide) ⟨by norm_num,by decide⟩
private theorem ub892 : p 892≤15493 := upperStep ub891 (by decide) ⟨by norm_num,by decide⟩
private theorem ub893 : p 893≤15511 := upperStep ub892 (by decide) ⟨by norm_num,by decide⟩
private theorem ub894 : p 894≤15541 := upperStep ub893 (by decide) ⟨by norm_num,by decide⟩
private theorem ub895 : p 895≤15559 := upperStep ub894 (by decide) ⟨by norm_num,by decide⟩
private theorem ub896 : p 896≤15583 := upperStep ub895 (by decide) ⟨by norm_num,by decide⟩
private theorem ub897 : p 897≤15601 := upperStep ub896 (by decide) ⟨by norm_num,by decide⟩
private theorem ub898 : p 898≤15607 := upperStep ub897 (by decide) ⟨by norm_num,by decide⟩
private theorem ub899 : p 899≤15619 := upperStep ub898 (by decide) ⟨by norm_num,by decide⟩
private theorem ub900 : p 900≤15643 := upperStep ub899 (by decide) ⟨by norm_num,by decide⟩
private theorem ub901 : p 901≤15649 := upperStep ub900 (by decide) ⟨by norm_num,by decide⟩
private theorem ub902 : p 902≤15661 := upperStep ub901 (by decide) ⟨by norm_num,by decide⟩
private theorem ub903 : p 903≤15667 := upperStep ub902 (by decide) ⟨by norm_num,by decide⟩
private theorem ub904 : p 904≤15679 := upperStep ub903 (by decide) ⟨by norm_num,by decide⟩
private theorem ub905 : p 905≤15727 := upperStep ub904 (by decide) ⟨by norm_num,by decide⟩
private theorem ub906 : p 906≤15733 := upperStep ub905 (by decide) ⟨by norm_num,by decide⟩
private theorem ub907 : p 907≤15739 := upperStep ub906 (by decide) ⟨by norm_num,by decide⟩
private theorem ub908 : p 908≤15787 := upperStep ub907 (by decide) ⟨by norm_num,by decide⟩
private theorem ub909 : p 909≤15817 := upperStep ub908 (by decide) ⟨by norm_num,by decide⟩
private theorem ub910 : p 910≤15823 := upperStep ub909 (by decide) ⟨by norm_num,by decide⟩
private theorem ub911 : p 911≤15859 := upperStep ub910 (by decide) ⟨by norm_num,by decide⟩
private theorem ub912 : p 912≤15877 := upperStep ub911 (by decide) ⟨by norm_num,by decide⟩
private theorem ub913 : p 913≤15889 := upperStep ub912 (by decide) ⟨by norm_num,by decide⟩
private theorem ub914 : p 914≤15901 := upperStep ub913 (by decide) ⟨by norm_num,by decide⟩
private theorem ub915 : p 915≤15907 := upperStep ub914 (by decide) ⟨by norm_num,by decide⟩
private theorem ub916 : p 916≤15913 := upperStep ub915 (by decide) ⟨by norm_num,by decide⟩
private theorem ub917 : p 917≤15919 := upperStep ub916 (by decide) ⟨by norm_num,by decide⟩
private theorem ub918 : p 918≤15937 := upperStep ub917 (by decide) ⟨by norm_num,by decide⟩
private theorem ub919 : p 919≤15973 := upperStep ub918 (by decide) ⟨by norm_num,by decide⟩
private theorem ub920 : p 920≤15991 := upperStep ub919 (by decide) ⟨by norm_num,by decide⟩
private theorem ub921 : p 921≤16033 := upperStep ub920 (by decide) ⟨by norm_num,by decide⟩
private theorem ub922 : p 922≤16057 := upperStep ub921 (by decide) ⟨by norm_num,by decide⟩
private theorem ub923 : p 923≤16063 := upperStep ub922 (by decide) ⟨by norm_num,by decide⟩
private theorem ub924 : p 924≤16069 := upperStep ub923 (by decide) ⟨by norm_num,by decide⟩
private theorem ub925 : p 925≤16087 := upperStep ub924 (by decide) ⟨by norm_num,by decide⟩
private theorem ub926 : p 926≤16111 := upperStep ub925 (by decide) ⟨by norm_num,by decide⟩
private theorem ub927 : p 927≤16141 := upperStep ub926 (by decide) ⟨by norm_num,by decide⟩
private theorem ub928 : p 928≤16183 := upperStep ub927 (by decide) ⟨by norm_num,by decide⟩
private theorem ub929 : p 929≤16189 := upperStep ub928 (by decide) ⟨by norm_num,by decide⟩
private theorem ub930 : p 930≤16231 := upperStep ub929 (by decide) ⟨by norm_num,by decide⟩
private theorem ub931 : p 931≤16249 := upperStep ub930 (by decide) ⟨by norm_num,by decide⟩
private theorem ub932 : p 932≤16267 := upperStep ub931 (by decide) ⟨by norm_num,by decide⟩
private theorem ub933 : p 933≤16273 := upperStep ub932 (by decide) ⟨by norm_num,by decide⟩
private theorem ub934 : p 934≤16333 := upperStep ub933 (by decide) ⟨by norm_num,by decide⟩
private theorem ub935 : p 935≤16339 := upperStep ub934 (by decide) ⟨by norm_num,by decide⟩
private theorem ub936 : p 936≤16363 := upperStep ub935 (by decide) ⟨by norm_num,by decide⟩
private theorem ub937 : p 937≤16369 := upperStep ub936 (by decide) ⟨by norm_num,by decide⟩
private theorem ub938 : p 938≤16381 := upperStep ub937 (by decide) ⟨by norm_num,by decide⟩
private theorem ub939 : p 939≤16411 := upperStep ub938 (by decide) ⟨by norm_num,by decide⟩
private theorem ub940 : p 940≤16417 := upperStep ub939 (by decide) ⟨by norm_num,by decide⟩
private theorem ub941 : p 941≤16447 := upperStep ub940 (by decide) ⟨by norm_num,by decide⟩
private theorem ub942 : p 942≤16453 := upperStep ub941 (by decide) ⟨by norm_num,by decide⟩
private theorem ub943 : p 943≤16477 := upperStep ub942 (by decide) ⟨by norm_num,by decide⟩
private theorem ub944 : p 944≤16519 := upperStep ub943 (by decide) ⟨by norm_num,by decide⟩
private theorem ub945 : p 945≤16561 := upperStep ub944 (by decide) ⟨by norm_num,by decide⟩
private theorem ub946 : p 946≤16567 := upperStep ub945 (by decide) ⟨by norm_num,by decide⟩
private theorem ub947 : p 947≤16573 := upperStep ub946 (by decide) ⟨by norm_num,by decide⟩
private theorem ub948 : p 948≤16603 := upperStep ub947 (by decide) ⟨by norm_num,by decide⟩
private theorem ub949 : p 949≤16633 := upperStep ub948 (by decide) ⟨by norm_num,by decide⟩
private theorem ub950 : p 950≤16651 := upperStep ub949 (by decide) ⟨by norm_num,by decide⟩
private theorem ub951 : p 951≤16657 := upperStep ub950 (by decide) ⟨by norm_num,by decide⟩
private theorem ub952 : p 952≤16693 := upperStep ub951 (by decide) ⟨by norm_num,by decide⟩
private theorem ub953 : p 953≤16699 := upperStep ub952 (by decide) ⟨by norm_num,by decide⟩
private theorem ub954 : p 954≤16729 := upperStep ub953 (by decide) ⟨by norm_num,by decide⟩
private theorem ub955 : p 955≤16741 := upperStep ub954 (by decide) ⟨by norm_num,by decide⟩
private theorem ub956 : p 956≤16747 := upperStep ub955 (by decide) ⟨by norm_num,by decide⟩
private theorem ub957 : p 957≤16759 := upperStep ub956 (by decide) ⟨by norm_num,by decide⟩
private theorem ub958 : p 958≤16831 := upperStep ub957 (by decide) ⟨by norm_num,by decide⟩
private theorem ub959 : p 959≤16843 := upperStep ub958 (by decide) ⟨by norm_num,by decide⟩
private theorem ub960 : p 960≤16879 := upperStep ub959 (by decide) ⟨by norm_num,by decide⟩
private theorem ub961 : p 961≤16903 := upperStep ub960 (by decide) ⟨by norm_num,by decide⟩
private theorem ub962 : p 962≤16921 := upperStep ub961 (by decide) ⟨by norm_num,by decide⟩
private theorem ub963 : p 963≤16927 := upperStep ub962 (by decide) ⟨by norm_num,by decide⟩
private theorem ub964 : p 964≤16963 := upperStep ub963 (by decide) ⟨by norm_num,by decide⟩
private theorem ub965 : p 965≤16981 := upperStep ub964 (by decide) ⟨by norm_num,by decide⟩
private theorem ub966 : p 966≤16987 := upperStep ub965 (by decide) ⟨by norm_num,by decide⟩
private theorem ub967 : p 967≤16993 := upperStep ub966 (by decide) ⟨by norm_num,by decide⟩
private theorem ub968 : p 968≤17011 := upperStep ub967 (by decide) ⟨by norm_num,by decide⟩
private theorem ub969 : p 969≤17029 := upperStep ub968 (by decide) ⟨by norm_num,by decide⟩
private theorem ub970 : p 970≤17041 := upperStep ub969 (by decide) ⟨by norm_num,by decide⟩
private theorem ub971 : p 971≤17047 := upperStep ub970 (by decide) ⟨by norm_num,by decide⟩
private theorem ub972 : p 972≤17053 := upperStep ub971 (by decide) ⟨by norm_num,by decide⟩
private theorem ub973 : p 973≤17077 := upperStep ub972 (by decide) ⟨by norm_num,by decide⟩
private theorem ub974 : p 974≤17107 := upperStep ub973 (by decide) ⟨by norm_num,by decide⟩
private theorem ub975 : p 975≤17137 := upperStep ub974 (by decide) ⟨by norm_num,by decide⟩
private theorem ub976 : p 976≤17167 := upperStep ub975 (by decide) ⟨by norm_num,by decide⟩
private theorem ub977 : p 977≤17191 := upperStep ub976 (by decide) ⟨by norm_num,by decide⟩
private theorem ub978 : p 978≤17203 := upperStep ub977 (by decide) ⟨by norm_num,by decide⟩
private theorem ub979 : p 979≤17209 := upperStep ub978 (by decide) ⟨by norm_num,by decide⟩
private theorem ub980 : p 980≤17239 := upperStep ub979 (by decide) ⟨by norm_num,by decide⟩
private theorem ub981 : p 981≤17257 := upperStep ub980 (by decide) ⟨by norm_num,by decide⟩
private theorem ub982 : p 982≤17293 := upperStep ub981 (by decide) ⟨by norm_num,by decide⟩
private theorem ub983 : p 983≤17299 := upperStep ub982 (by decide) ⟨by norm_num,by decide⟩
private theorem ub984 : p 984≤17317 := upperStep ub983 (by decide) ⟨by norm_num,by decide⟩
private theorem ub985 : p 985≤17341 := upperStep ub984 (by decide) ⟨by norm_num,by decide⟩
private theorem ub986 : p 986≤17359 := upperStep ub985 (by decide) ⟨by norm_num,by decide⟩
private theorem ub987 : p 987≤17377 := upperStep ub986 (by decide) ⟨by norm_num,by decide⟩
private theorem ub988 : p 988≤17383 := upperStep ub987 (by decide) ⟨by norm_num,by decide⟩
private theorem ub989 : p 989≤17389 := upperStep ub988 (by decide) ⟨by norm_num,by decide⟩
private theorem ub990 : p 990≤17401 := upperStep ub989 (by decide) ⟨by norm_num,by decide⟩
private theorem ub991 : p 991≤17419 := upperStep ub990 (by decide) ⟨by norm_num,by decide⟩
private theorem ub992 : p 992≤17431 := upperStep ub991 (by decide) ⟨by norm_num,by decide⟩
private theorem ub993 : p 993≤17443 := upperStep ub992 (by decide) ⟨by norm_num,by decide⟩
private theorem ub994 : p 994≤17449 := upperStep ub993 (by decide) ⟨by norm_num,by decide⟩
private theorem ub995 : p 995≤17467 := upperStep ub994 (by decide) ⟨by norm_num,by decide⟩
private theorem ub996 : p 996≤17491 := upperStep ub995 (by decide) ⟨by norm_num,by decide⟩
private theorem ub997 : p 997≤17497 := upperStep ub996 (by decide) ⟨by norm_num,by decide⟩
private theorem ub998 : p 998≤17509 := upperStep ub997 (by decide) ⟨by norm_num,by decide⟩
private theorem ub999 : p 999≤17539 := upperStep ub998 (by decide) ⟨by norm_num,by decide⟩
private theorem ub1000 : p 1000≤17551 := upperStep ub999 (by decide) ⟨by norm_num,by decide⟩
theorem intermediate {i:ℕ} (h:i≤1000) : p i≤20000 := (mono.monotone h).trans (ub1000.trans (by decide))
end PrimeIndex

namespace ReciprocalLimit
open Filter Finset
open scoped Topology

private theorem forward_powers (b : ℕ→ℝ) (bn : ∀n,b n≠0) (q : ℝ)
    (rat : Tendsto (fun n => b n/b (n+1)) atTop (𝓝 q)) (k:ℕ) :
    Tendsto (fun n => b n/b (n+k)) atTop (𝓝 (q^k)) := by
  induction k with
  | zero => simp [bn]
  | succ k ih =>
    have step := (tendsto_add_atTop_iff_nat k).mpr rat
    rw [pow_succ]
    convert ih.mul step using 1
    funext n
    rw [Nat.add_succ]
    field_simp [bn]

private theorem relative_bound (b : ℕ→ℝ) (bn : ∀n,b n≠0) {q θ : ℝ} (hq : |q|<θ)
    (rat : Tendsto (fun n => b n/b (n+1)) atTop (𝓝 q)) :
    ∃C:ℝ, 0≤C ∧ ∀ᶠ n in atTop, ∀k≤n, |b (n-k)/b n|≤C*θ^k := by
  have hθ : 0<θ := (abs_nonneg _).trans_lt hq
  obtain ⟨N,hN⟩:=eventually_atTop.mp (rat.abs.eventually_lt_const hq)
  let g (n:ℕ) := |b n| *θ^n
  have gp (n) : 0<g n := mul_pos (abs_pos.mpr (bn _)) (pow_pos hθ n)
  have mon : MonotoneOn g (Set.Ici N) := monotoneOn_nat_Ici_of_le_succ (by
    intro n hn
    have h := hN n hn
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr (bn _))] at h
    dsimp [g]
    rw [pow_succ]
    nlinarith [mul_lt_mul_of_pos_right h (pow_pos hθ n)])
  let S := ∑ i∈range (N+1), g i
  have early (i:ℕ) (hi:i≤N) : g i≤S :=
    single_le_sum (fun i _ => (gp i).le) (mem_range.mpr (by omega))
  let C := S/g N
  have one : 1≤C := (one_le_div (gp _)).mpr (early N le_rfl)
  refine ⟨C,zero_le_one.trans one,eventually_atTop.mpr ⟨N,fun n hn k hk => ?_⟩⟩
  have rel : g (n-k) ≤ C*g n := by
    by_cases h : N≤n-k
    · exact (mon h hn (Nat.sub_le _ _)).trans (le_mul_of_one_le_left (gp _).le one)
    · have hn' := mon (by simp) hn hn
      calc
        _ ≤ S := early _ (by omega)
        _ = C*g N := by dsimp [C]; field_simp [(gp N).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hn' (zero_le_one.trans one)
  rw [abs_div,div_le_iff₀ (abs_pos.mpr (bn n))]
  apply le_of_mul_le_mul_right ?_ (pow_pos hθ (n-k))
  dsimp [g] at rel
  calc
    _ ≤ C*(|b n| * θ^n) := rel
    _ = _ := by rw [show θ^n=θ^k*θ^(n-k) by rw [←pow_add,Nat.add_sub_of_le hk]]; ring

theorem real_zero (a b : ℕ→ℝ) (bn : ∀n,b n≠0) (q θ : ℝ) (hq : |q|<θ)
    (rat : Tendsto (fun n => b n/b (n+1)) atTop (𝓝 q))
    (sum : Summable (fun k => |a k| *θ^k))
    (rec : ∀n, 0<n → ∑k∈range (n+1), a k*b (n-k)=0) :
    ∑' k, a k*q^k = 0 := by
  let f (n k : ℕ) : ℝ := if k≤n then a k*(b (n-k)/b n) else 0
  obtain ⟨C,hC,bound⟩ := relative_bound b bn hq rat
  have dom := sum.mul_left C
  have pt (k) : Tendsto (fun n => f n k) atTop (𝓝 (a k*q^k)) := by
    apply (tendsto_add_atTop_iff_nat k).mp
    simpa [f] using (forward_powers b bn q rat k).const_mul (a k)
  have est : ∀ᶠ n in atTop,∀k, ‖f n k‖ ≤ C*(|a k| *θ^k) := by
    filter_upwards [bound] with n hn k
    by_cases hk : k≤n
    · simp only [f,if_pos hk,Real.norm_eq_abs,abs_mul]
      calc
        _ ≤ |a k| *(C*θ^k) := mul_le_mul_of_nonneg_left (hn k hk) (abs_nonneg _)
        _ = _ := by ring
    · simp [f,hk]; positivity [abs_nonneg q |>.trans hq.le]
  have limit := tendsto_tsum_of_dominated_convergence dom pt est
  have zero : ∀ᶠ n in atTop,(∑' k,f n k)=0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [tsum_eq_sum (s:=range (n+1)) (fun k hk => by
      have : ¬ k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      simp [f,this])]
    have eq : ∑k∈range (n+1),f n k=(∑k∈range (n+1),a k*b (n-k))/b n := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro k hk
      simp [f,Nat.le_of_lt_succ (mem_range.mp hk),mul_div_assoc]
    rw [eq,rec n hn,zero_div]
  exact tendsto_nhds_unique limit ((tendsto_const_nhds (x:=(0:ℝ))).congr' (zero.mono (fun _ h => h.symm)))

theorem complex_obstruction (a b : ℕ→ℝ) (bn : ∀n,b n≠0) (l : ℝ)
    (rat : Tendsto (fun n => b (n+1)/b n) atTop (𝓝 l))
    (conv : ∀n, ∑k∈range (n+1), a k*b (n-k)=if n=0 then 1 else 0)
    (z : ℂ) (hz : z≠0) (sum : Summable (fun n => ‖(a n:ℂ)*z^n‖))
    (zero : ∑' n, (a n:ℂ)*z^n=0) : 1 ≤ |l| *‖z‖ := by
  by_contra! lt
  have sz : Summable (fun n => ‖(b n:ℂ)*z^n‖) := by
    apply summable_of_ratio_test_tendsto_lt_one lt
    · exact Eventually.of_forall (fun n => norm_ne_zero_iff.mpr (mul_ne_zero (by exact_mod_cast bn n) (pow_ne_zero _ hz)))
    · convert rat.abs.mul_const ‖z‖ using 1
      funext n
      simp [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_div,pow_succ]
      field_simp [(norm_pos_iff.mpr hz).ne']
  have prod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm sum sz
  have term (n:ℕ) : ∑k∈range (n+1), ((a k:ℂ)*z^k)*((b (n-k):ℂ)*z^(n-k)) =
      if n=0 then 1 else 0 := by
    have eq : ∑k∈range (n+1), ((a k:ℂ)*z^k)*((b (n-k):ℂ)*z^(n-k)) =
        ((∑k∈range (n+1),a k*b (n-k):ℝ):ℂ)*z^n := by
      push_cast
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro k hk
      have h : k+(n-k)=n := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
      have power : z^k*z^(n-k)=z^n := by rw [←pow_add,h]
      linear_combination (a k:ℂ)*(b (n-k):ℂ)*power
    rw [eq,conv]
    by_cases hn : n=0
    · subst n; norm_num
    · simp [hn]
  simp [zero,term] at prod
end ReciprocalLimit

namespace BallArithmetic
def scale : ℤ := 1000000000000

structure Ball where
  x : ℤ
  y : ℤ
  e : ℕ
  deriving DecidableEq

def Ball.size (b:Ball) : ℤ := |b.x|+|b.y|
def exactNat (n:ℕ) : Ball := ⟨n*scale,0,0⟩
def origin := exactNat 0

def step (b a z h:Ball) : Prop :=
    (a.e:ℤ)*scale + (z.size+z.e)*h.e + z.e*h.size +
      |(a.x-b.x)*scale+z.x*h.x-z.y*h.y| +
      |(a.y-b.y)*scale+z.x*h.y+z.y*h.x| ≤ (b.e:ℤ)*scale
instance (b a z h:Ball) : Decidable (step b a z h) := inferInstanceAs (Decidable (_≤_))

noncomputable section
private def point (b:Ball) : ℂ := ⟨b.x,b.y⟩
def center (b:Ball) : ℂ := point b / (scale:ℂ)
def covers (b:Ball) (z:ℂ) := ‖(scale:ℂ)*z-point b‖≤(b.e:ℝ)

private theorem scale_pos : (0:ℝ)<(scale:ℝ) := by norm_num [scale]
private theorem bound (b:Ball) : ‖point b‖≤(b.size:ℝ) := by
  simpa [point,Ball.size] using Complex.norm_le_abs_re_add_abs_im (point b)

theorem covers_iff (b:Ball) (z:ℂ) : covers b z ↔ ‖z-center b‖ ≤ (b.e:ℝ)/(scale:ℝ) := by
  rw [le_div_iff₀ scale_pos]
  have eq : (z-center b)*(scale:ℂ)=(scale:ℂ)*z-point b := by
    dsimp [center]; field_simp [show (scale:ℂ)≠0 by norm_num [scale]]
  rw [covers,←eq,norm_mul]
  norm_num [scale]

theorem exact_covers (n:ℕ) : covers (exactNat n) n := by
  rw [covers_iff]
  have eq : center (exactNat n) = (n:ℂ) := by
    apply Complex.ext <;> simp [center,point,exactNat,scale]
  rw [eq]; simp [exactNat]

theorem center_re (b:Ball) : (center b).re=(b.x:ℝ)/scale := by simp [center,point]
theorem center_im (b:Ball) : (center b).im=(b.y:ℝ)/scale := by simp [center,point]

theorem distance_bound {b:Ball} {z:ℂ} (hc:covers b z) (t:ℂ) :
    ‖z-t‖ ≤ (b.e:ℝ)/scale + (|(b.x:ℝ)/scale-t.re|+|(b.y:ℝ)/scale-t.im|) := by
  apply (show ‖z-t‖ ≤ ‖z-center b‖+‖center b-t‖ by simpa [dist_eq_norm] using dist_triangle z (center b) t).trans
  apply add_le_add ((covers_iff _ _).mp hc)
  simpa [center_re,center_im] using Complex.norm_le_abs_re_add_abs_im (center b - t)

theorem re_lower {b:Ball} {z:ℂ} (hc:covers b z) : (b.x:ℝ)/scale-(b.e:ℝ)/scale ≤ z.re := by
  have sub := (Complex.abs_re_le_norm (z-center b)).trans ((covers_iff _ _).mp hc)
  rw [Complex.sub_re,center_re,abs_le] at sub
  linarith [sub.1]

theorem input_real (b:Ball) (h:b.y=0) (x:ℝ) (lo:(b.x:ℝ)/scale-b.e/scale≤x)
    (hi:x≤(b.x:ℝ)/scale+b.e/scale) : covers b (x:ℂ) := by
  have eq : center b = ((b.x:ℝ)/scale:ℝ) := by
    apply Complex.ext <;> simp [center_re,center_im,h]
  rw [covers_iff,eq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  exact ⟨by linarith,by linarith⟩

theorem step_correct {b a z h:Ball} {av zv hv:ℂ} (chk : step b a z h)
    (ha:covers a av) (hz:covers z zv) (hh:covers h hv) : covers b (av+zv*hv) := by
  let s : ℂ := scale
  have sn : ‖s‖=(scale:ℝ) := by norm_num [s,scale]
  change ‖s*av-point a‖≤_ at ha
  change ‖s*zv-point z‖≤_ at hz
  change ‖s*hv-point h‖≤_ at hh
  have zn : ‖s*zv‖≤(z.size:ℝ)+z.e := by
    calc
      _ = ‖point z+(s*zv-point z)‖ := by abel_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (bound _) hz)
  let err : ℂ := s*(point a-point b)+point z*point h
  let ex : ℤ := (a.x-b.x)*scale+z.x*h.x-z.y*h.y
  let ey : ℤ := (a.y-b.y)*scale+z.x*h.y+z.y*h.x
  have exr : err.re=(ex:ℝ) := by simp [err,ex,s,point,Complex.mul_re]; ring
  have eyr : err.im=(ey:ℝ) := by simp [err,ey,s,point,Complex.mul_im]; ring
  have er : ‖err‖≤ |(ex:ℝ)|+|(ey:ℝ)| := by simpa [exr,eyr] using Complex.norm_le_abs_re_add_abs_im err
  have num : (a.e:ℝ)*scale+((z.size:ℝ)+z.e)*h.e+z.e*(h.size:ℝ)+|(ex:ℝ)|+|(ey:ℝ)| ≤ (b.e:ℝ)*scale := by
    exact_mod_cast chk
  apply le_of_mul_le_mul_right ?_ scale_pos
  change ‖s*(av+zv*hv)-point b‖*(scale:ℝ) ≤ _
  rw [←sn,←norm_mul]
  have e : (s*(av+zv*hv)-point b)*s=(s*av-point a)*s+(s*zv)*(s*hv-point h)+(s*zv-point z)*point h+err := by dsimp [err]; ring
  rw [e]
  calc
    _ ≤ ((‖(s*av-point a)*s‖+‖(s*zv)*(s*hv-point h)‖)+‖(s*zv-point z)*point h‖)+‖err‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by
      rw [sn]
      apply le_trans _ num
      have a1:=mul_le_mul_of_nonneg_right ha scale_pos.le
      have a2:=mul_le_mul zn hh (norm_nonneg _) (by exact_mod_cast (show 0≤z.size+(z.e:ℤ) by unfold Ball.size; positivity))
      have a3:=mul_le_mul hz (bound h) (norm_nonneg _) (by positivity)
      simp only [norm_mul,sn] at a1 a2 a3 ⊢
      linarith
end
end BallArithmetic

noncomputable section
namespace PrimeAnalytic
open Finset
open scoped Topology

def R : ℝ := 4/5
private def rate : ℝ := 31/25

private theorem growthR (n:ℕ) : (PrimeIndex.p n:ℝ) ≤ 10^25*(8/7:ℝ)^n := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (PrimeIndex.growth n)
  push_cast at h
  exact h

theorem global {x:ℝ} (hx : 0≤x) (hr:x≤R) :
    Summable (fun n => (PrimeIndex.p n:ℝ)*x^n) := by
  have r : (8/7:ℝ)*x < 1 := by dsimp [R] at hr; linarith
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((summable_geometric_of_lt_one (by positivity) r).mul_left (10^25))
  intro n
  have h : (PrimeIndex.p n:ℝ) ≤ 10^25*(8/7:ℝ)^n := growthR n
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hx _)

def value (z:ℂ) := ∑' n, (PrimeIndex.p n:ℂ)*z^n
def head (z:ℂ) := ∑ n ∈ range 144,(PrimeIndex.p n:ℂ)*z^n
def rest (z:ℂ) := ∑' n, (PrimeIndex.p (n+144):ℂ)*z^(n+144)

theorem sumNorm {z:ℂ} (hz:‖z‖≤R) : Summable (fun n => ‖(PrimeIndex.p n:ℂ)*z^n‖) := by
  simpa [norm_mul] using global (norm_nonneg z) hz

theorem split {z:ℂ} (hz:‖z‖≤R) : value z = head z + rest z :=
  ((sumNorm hz).of_norm.sum_add_tsum_nat_add 144).symm

private theorem expBound (j:ℕ) : (PrimeIndex.p (j+144):ℝ) ≤ 20000*rate^j := by
  by_cases h : j+144≤1000
  · have ha : (PrimeIndex.p (j+144):ℝ)≤20000 := by exact_mod_cast PrimeIndex.intermediate h
    have := one_le_pow₀ (n:=j) (by norm_num [rate] : 1≤rate)
    linarith
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show 856≤j by omega)
    have v := growthR (856+k+144)
    have hv : (PrimeIndex.p (856+k+144):ℝ)≤10^25*(8/7:ℝ)^(1000+k) := by
      rw [show 1000+k=856+k+144 by omega]; exact v
    have start : (10:ℝ)^25*(8/7:ℝ)^1000 ≤ 20000*rate^856  := by
      have a : (500:ℝ)*(8/7)^125 ≤ rate^107 := by norm_num [rate]
      calc
        _ ≤ 20000*(500*(8/7:ℝ)^125)^8 := by
          rw [mul_pow,←pow_mul,←mul_assoc]
          exact mul_le_mul_of_nonneg_right (by norm_num : (10:ℝ)^25≤20000*500^8) (by positivity)
        _ ≤ 20000*(rate^107)^8 := by gcongr
        _ = _ := by rw [←pow_mul]
    have inc : (8/7:ℝ)^k ≤ rate^k := by gcongr; norm_num [rate]
    apply hv.trans
    rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
    exact mul_le_mul start inc (by positivity) (by unfold rate; positivity)

private theorem lineBound (j:ℕ) : (j:ℝ)+144 ≤ 250*(251/250:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have ge := one_le_pow₀ (n:=j) (by norm_num : (1:ℝ)≤251/250)
    rw [pow_succ,Nat.cast_succ]; linarith

private theorem powers {z w:ℂ} (hz:‖z‖≤R) (hw:‖w‖≤R) (n:ℕ) :
    ‖z^n-w^n‖*R ≤ n*R^n*‖z-w‖ := by
  have hr : 0≤R := by norm_num [R]
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : z^(n+1)-w^(n+1)=z^n*(z-w)+(z^n-w^n)*w := by rw [pow_succ,pow_succ]; ring
    rw [eq]
    calc
      _ ≤ (‖z^n*(z-w)‖+‖(z^n-w^n)*w‖)*R := mul_le_mul_of_nonneg_right (norm_add_le _ _) hr
      _ ≤ (R^n*‖z-w‖+‖z^n-w^n‖*R)*R := by simp only [norm_mul,norm_pow]; gcongr
      _ ≤ (R^n*‖z-w‖+n*R^n*‖z-w‖)*R := by gcongr
      _ = _ := by rw [pow_succ,Nat.cast_succ]; ring

private theorem geoTail {d u v:ℝ} {f : ℕ→ℂ} (_hu:0≤u) (hv:0≤v) (h:d≥0)
    (r:v<1) (hb : ∀j,‖f j‖≤(d*u)*v^j) (out:ℝ) (ho : u/(1-v)≤out) :
    ‖∑' j,f j‖ ≤ d*out := by
  have b := (summable_geometric_of_lt_one hv r).mul_left (d*u)
  apply (tsum_of_norm_bounded b.hasSum hb).trans
  rw [_root_.tsum_mul_left,tsum_geometric_of_lt_one hv r]
  simpa [div_eq_mul_inv,mul_assoc] using (mul_le_mul_of_nonneg_left ho h)

theorem rest_bound {z:ℂ} (hz:‖z‖≤R) : ‖rest z‖≤1/10^7 := by
  let v:=rate*R
  let u:=20000*R^144
  have hr : 0≤R := by norm_num [R]
  have b (j:ℕ) : ‖(PrimeIndex.p (j+144):ℂ)*z^(j+144)‖ ≤ (1*u)*v^j := by
    simp only [norm_mul,norm_natCast,norm_pow,one_mul]
    calc
      _ ≤ (20000*rate^j)*R^(j+144) := mul_le_mul (expBound j) (pow_le_pow_left₀ (norm_nonneg _) hz _) (pow_nonneg (norm_nonneg _) _) (by dsimp [rate]; positivity)
      _ = _ := by dsimp [u,v]; rw [pow_add,mul_pow]; ring
  simpa only [one_mul,rest] using geoTail (d:=1) (u:=u) (v:=v) (by dsimp [u]; positivity) (by norm_num [v,rate,R])
    (by norm_num) (by norm_num [v,rate,R]) b (1/10^7) (by norm_num [v,u,rate,R])

theorem rest_lipschitz {z w:ℂ} (hz:‖z‖≤R) (hw:‖w‖≤R) :
    ‖rest z-rest w‖≤‖z-w‖/1000 := by
  let v:=(251/250:ℝ)*rate*R
  let u:=(250*20000)*R^143
  have hr : 0<R := by norm_num [R]
  have ss (z:ℂ) (hz:‖z‖≤R) : Summable (fun j => (PrimeIndex.p (j+144):ℂ)*z^(j+144)) :=
    (summable_nat_add_iff 144).mpr (sumNorm hz).of_norm
  unfold rest
  rw [←(ss z hz).tsum_sub (ss w hw)]
  have b (j:ℕ) : ‖(PrimeIndex.p (j+144):ℂ)*z^(j+144)-(PrimeIndex.p (j+144):ℂ)*w^(j+144)‖≤
      (‖z-w‖*u)*v^j := by
    rw [←mul_sub,norm_mul,norm_natCast]
    have base := powers hz hw (j+144)
    have pw : ‖z^(j+144)-w^(j+144)‖ ≤ ((j:ℝ)+144)*R^(j+143)*‖z-w‖ := by
      apply le_of_mul_le_mul_right ?_ hr
      apply base.trans_eq
      have e : R^(j+144)=R^(j+143)*R := pow_succ R (j+143)
      rw [e]; push_cast; ring
    calc
      _ ≤ (20000*rate^j)*((250*(251/250:ℝ)^j)*R^(j+143)*‖z-w‖) :=
        mul_le_mul (expBound j) (pw.trans (by gcongr; exact lineBound j)) (norm_nonneg _) (by dsimp [rate]; positivity)
      _ = _ := by dsimp [u,v]; rw [pow_add,mul_pow,mul_pow]; ring
  simpa [div_eq_mul_inv] using geoTail (u:=u) (v:=v) (by dsimp [u]; positivity) (by norm_num [v,R,rate])
    (norm_nonneg _) (by norm_num [v,R,rate]) b (1/1000) (by norm_num [u,v,R,rate])
end PrimeAnalytic


end

namespace CertifiedHorner
open BallArithmetic Finset

noncomputable def horner (z:ℂ) (i:ℕ) : ℕ→ℂ
  | 0 => 0
  | k+1 => (PrimeIndex.data i:ℂ)+z*horner z (i+1) k

noncomputable def quotient (z w:ℂ) (i:ℕ) : ℕ→ℂ
  | 0 => 0
  | k+1 => horner z (i+1) k+w*quotient z w (i+1) k

private theorem horner_sum (z:ℂ) (i k:ℕ) : horner z i k =
    ∑j∈range k,(PrimeIndex.data (i+j):ℂ)*z^j := by
  induction k generalizing i with
  | zero => simp [horner]
  | succ k ih =>
    rw [horner,ih,sum_range_succ',Finset.mul_sum]
    simp only [Nat.add_zero,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show i+1+j=i+(j+1) by omega,pow_succ]
    ring

theorem head_eq (z:ℂ) : PrimeAnalytic.head z = horner z 0 144 := by
  rw [PrimeAnalytic.head,horner_sum]
  apply sum_congr rfl
  intro j hj
  rw [zero_add,PrimeIndex.first _ (mem_range.mp hj)]

theorem diff (z w:ℂ) (i k:ℕ) : horner z i k-horner w i k = (z-w)*quotient z w i k := by
  induction k generalizing i with
  | zero => simp [quotient,horner]
  | succ k ih =>
    simp only [quotient,horner]
    linear_combination w*ih (i+1)

def valid (z:Ball) (i:ℕ) : List Ball → Bool
  | [] => true
  | b::xs => decide (step b (exactNat (PrimeIndex.data i)) z (xs.headD origin)) && valid z (i+1) xs

theorem verify (z:Ball) (i:ℕ) (xs:List Ball) (hv:valid z i xs=true)
    {v:ℂ} (hz:covers z v) : covers (xs.headD origin) (horner v i xs.length) := by
  induction xs generalizing i with
  | nil => simpa [horner,origin] using exact_covers 0
  | cons b xs ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    exact step_correct hv.1 (exact_covers _) hz (ih (i+1) hv.2)

def validQ (z w:Ball) (i:ℕ) : List (Ball×Ball) → Bool
  | [] => true
  | (b,d)::xs =>
    let l := xs.headD (origin,origin)
    decide (step b (exactNat (PrimeIndex.data i)) z l.1) && decide (step d l.1 w l.2) && validQ z w (i+1) xs

theorem verifyQ (z w:Ball) (i:ℕ) (xs:List (Ball×Ball)) (hv:validQ z w i xs=true)
    {v t:ℂ} (hz:covers z v) (hw:covers w t) :
    covers (xs.headD (origin,origin)).1 (horner v i xs.length) ∧
    covers (xs.headD (origin,origin)).2 (quotient v t i xs.length) := by
  induction xs generalizing i with
  | nil => simpa [horner,quotient,origin] using exact_covers 0
  | cons row xs ih =>
    obtain ⟨b,d⟩:=row
    simp only [validQ,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨v',t'⟩:=ih (i+1) hv.2
    exact ⟨step_correct hv.1.1 (exact_covers _) hz v',step_correct hv.1.2 v' hw t'⟩
end CertifiedHorner

namespace PrimeCertificates
open BallArithmetic CertifiedHorner

noncomputable def c : ℂ := ⟨-7486422/10^9,795764297/10^9⟩
noncomputable def D : ℂ := ⟨-28,29⟩
noncomputable def δ : ℝ := 1/10^6

private def cell0 : List Ball := [
  ⟨2783598304872,0,1562208334353⟩,
  ⟨5354160882702,0,1869101654148⟩,
  ⟨9709002053712,0,2184673910595⟩,
  ⟨11798092630207,0,2546497190896⟩,
  ⟨24383374437832,0,2802131263028⟩,
  ⟨16021111824975,0,3252334206519⟩,
  ⟨34258905619080,0,3530122357850⟩,
  ⟨33956945245613,0,3882075677849⟩,
  ⟨41959434608746,0,4196978431548⟩,
  ⟨39416590973021,0,4630338805481⟩,
  ⟨50264646383466,0,5002538407109⟩,
  ⟨59346480782900,0,5325884246653⟩,
  ⟨55433040275682,0,5791214054007⟩,
  ⟨68021536157864,0,6176181065042⟩,
  ⟨74893287418585,0,6550018715386⟩,
  ⟨81405349309733,0,6915564811267⟩,
  ⟨88374159606688,0,7263609770228⟩,
  ⟨87143924308968,0,7717888395456⟩,
  ⟨96325175480676,0,8142279627434⟩,
  ⟨107523586691205,0,8497793492242⟩,
  ⟨108541477217518,0,8926281283778⟩,
  ⟨114867965438072,0,9363039644752⟩,
  ⟨122072424840544,0,9796417917805⟩,
  ⟨128162000202484,0,10242991144092⟩,
  ⟨128048253711131,0,10802984965878⟩,
  ⟨143430788938246,0,11262625130186⟩,
  ⟨161992648967307,0,11547146272617⟩,
  ⟨146041080676436,0,12152040955201⟩,
  ⟨173916088029923,0,12472612318533⟩,
  ⟨168995443771526,0,12950211589235⟩,
  ⟨182862928544094,0,13330531228042⟩,
  ⟨188110566928134,0,13723936426799⟩,
  ⟨189065946757925,0,14200765115406⟩,
  ⟨203090861259778,0,14577661687073⟩,
  ⟨208138588876473,0,14969911657645⟩,
  ⟨209347823648923,0,15441329827541⟩,
  ⟨215431335048987,0,15935547674285⟩,
  ⟨230563384064778,0,16316881716843⟩,
  ⟨226586178965361,0,16855693099719⟩,
  ⟨246874693377319,0,17212199290627⟩,
  ⟨236349595711341,0,17822286680294⟩,
  ⟨257333846715757,0,18257016995433⟩,
  ⟨253544321630785,0,18859641218810⟩,
  ⟨265975464595829,0,19418684889202⟩,
  ⟨280666076703709,0,19887948663006⟩,
  ⟨277249426407988,0,20527913541131⟩,
  ⟨312064220434301,0,20783888482127⟩,
  ⟨290712101035808,0,21437484023974⟩,
  ⟨325444951065641,0,21711777669566⟩,
  ⟨311815935154741,0,22267598100163⟩,
  ⟨336741669644773,0,22572909037003⟩,
  ⟨335566133784415,0,22972915455872⟩,
  ⟨344677925353124,0,23330551736197⟩,
  ⟨340726443996033,0,23839338982807⟩,
  ⟨353363245719323,0,24277873014144⟩,
  ⟨352554608610383,0,24838675508142⟩,
  ⟨368819544621736,0,25285539000462⟩,
  ⟨371022800480335,0,25809692493072⟩,
  ⟨383463110501162,0,26270504514759⟩,
  ⟨390523034284239,0,26736208232757⟩,
  ⟨404415194559696,0,27101272875950⟩,
  ⟨409631498971814,0,27476098923502⟩,
  ⟨410626667972300,0,27929081967310⟩,
  ⟨416982008924064,0,28396008569698⟩,
  ⟨424149829937697,0,28867669619345⟩,
  ⟨422666882618797,0,29480416983262⟩,
  ⟨439788085563433,0,29978832392148⟩,
  ⟨440904018332149,0,30584415203744⟩,
  ⟨469963151324255,0,30887344765238⟩,
  ⟨448300760223168,0,31604481578060⟩,
  ⟨483427606065819,0,31952045627795⟩,
  ⟨469298278011658,0,32607271440811⟩,
  ⟨494859329509006,0,33026912277435⟩,
  ⟨485257994274278,0,33701484186257⟩,
  ⟨505069213619964,0,34235148770008⟩,
  ⟨510388300165125,0,34819118772429⟩,
  ⟨518871999790317,0,35416523468812⟩,
  ⟨530956190742455,0,35974463855663⟩,
  ⟨553706424454026,0,36316416937483⟩,
  ⟨555293429264729,0,36719061339592⟩,
  ⟨560897232679709,0,37134807413869⟩,
  ⟨569019387073385,0,37527581344314⟩,
  ⟨573943635462368,0,37941607376292⟩,
  ⟨582928716873183,0,38318748019220⟩,
  ⟨579138137303894,0,38849401628651⟩,
  ⟨599189666915690,0,39199413490255⟩,
  ⟨588965502329283,0,39796680888923⟩,
  ⟨609567616089800,0,40221357109749⟩,
  ⟨606263344647873,0,40803831627062⟩,
  ⟨618078292510638,0,41347316213348⟩,
  ⟨633551374589666,0,41784905038721⟩,
  ⟨621522064013123,0,42519849048195⟩,
  ⟨644416426650003,0,43080804643837⟩,
  ⟨645820410603171,0,43760061889121⟩,
  ⟨666894716694386,0,44279847413051⟩,
  ⟨678228931181732,0,44752482216598⟩,
  ⟨679074373102562,0,45330065691019⟩,
  ⟨700857938917381,0,45711676818189⟩,
  ⟨680815315660468,0,46501856715540⟩,
  ⟨721504361066073,0,46853815252767⟩,
  ⟨707930970074828,0,47505847658539⟩,
  ⟨740405117365298,0,47813479614340⟩,
  ⟨706787152552002,0,48723300259299⟩,
  ⟨757095679299045,0,49074505335076⟩,
  ⟨716068978667879,0,50154553877158⟩,
  ⟨775785423913805,0,50571545097793⟩,
  ⟨768526445823740,0,51206205656244⟩,
  ⟨800601338636521,0,51498361154109⟩,
  ⟨790347506493307,0,52023771653677⟩,
  ⟨810987293341833,0,52358038108629⟩,
  ⟨807635183057990,0,52828247900505⟩,
  ⟨819510878656521,0,53230452396622⟩,
  ⟨812049677896481,0,53849789278644⟩,
  ⟨836762313782246,0,54237825445457⟩,
  ⟨820619284086037,0,54975105492976⟩,
  ⟨848737417033604,0,55457359725069⟩,
  ⟨866365184719233,0,55784743645098⟩,
  ⟨859218813054942,0,56305635602388⟩,
  ⟨875912618342931,0,56695909841376⟩,
  ⟨877571278294691,0,57157836078365⟩,
  ⟨890703138673408,0,57530058556184⟩,
  ⟨896884903271863,0,57898746581606⟩,
  ⟨904273138702396,0,58244165434782⟩,
  ⟨910129347679497,0,58584435735984⟩,
  ⟨910311939454607,0,59006920616001⟩,
  ⟨948175314978277,0,58943411473465⟩,
  ⟨907713885741871,0,59496234877114⟩,
  ⟨966712526042068,0,59265410376984⟩,
  ⟨922269808200549,0,59671297218095⟩,
  ⟨986324053078668,0,59177808193264⟩,
  ⟨935461519900104,0,59355673993140⟩,
  ⟨1022906006476059,0,58211686140236⟩,
  ⟨919484436220878,0,58397663359343⟩,
  ⟨1058432461941742,0,56459071981338⟩,
  ⟨889609572137471,0,56673690412023⟩,
  ⟨1126844987761942,0,53235160081247⟩,
  ⟨833212713953089,0,53525001446041⟩,
  ⟨1213698141011951,0,47942218354238⟩,
  ⟨745780138397522,0,48274958280335⟩,
  ⟨1378056967114258,0,38811557739258⟩,
  ⟨613260994140625,0,38932244140625⟩,
  ⟨1592049531250000,0,23789531250000⟩,
  ⟨356762500000000,0,24162500000000⟩,
  ⟨1933000000000000,0,0⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real0 (x:ℝ) (lo:(-4/5:ℝ)≤x) (hi:x≤(-31/40:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-787500000000,0,12500000000⟩
  have hv : valid z 0 cell0=true := by decide
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 cell0 hv inBox)
  change (2783598304872:ℝ)/scale-1562208334353/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
private def cell1 : List Ball := [
  ⟨2623556163012,0,1244673800099⟩,
  ⟨5739598474739,0,1513456540856⟩,
  ⟨9521838065916,0,1799269116170⟩,
  ⟨12430376306995,0,2121147628815⟩,
  ⟨24353604843285,0,2344164604224⟩,
  ⟨16585436271102,0,2757221484948⟩,
  ⟨34642050791998,0,2998962387157⟩,
  ⟨34567802240002,0,3312083689234⟩,
  ⟨42534029849178,0,3587623633702⟩,
  ⟨39955370689603,0,3984750322685⟩,
  ⟨51206071226750,0,4315708944968⟩,
  ⟨60057611505901,0,4599985549862⟩,
  ⟨56317886549638,0,5027112216762⟩,
  ⟨69091296328344,0,5372220661493⟩,
  ⟨75945840880860,0,5706964710299⟩,
  ⟨82693979172642,0,6030051575020⟩,
  ⟨89581666658830,0,6335846118431⟩,
  ⟨88417486349075,0,6749196824602⟩,
  ⟨97813132656951,0,7131009892116⟩,
  ⟨109097530941703,0,7441665490766⟩,
  ⟨110036024994488,0,7827374423657⟩,
  ⟨116674065580999,0,8217998198572⟩,
  ⟨123706143500329,0,8608608264280⟩,
  ⟨130221451147109,0,9007535645084⟩,
  ⟨129545637839857,0,9533180867207⟩,
  ⟨146169655291991,0,9943303452976⟩,
  ⟨163711927485914,0,10189554012130⟩,
  ⟨148574521329949,0,10751448381297⟩,
  ⟨176295709731215,0,11029357431814⟩,
  ⟨171415462647587,0,11466663417702⟩,
  ⟨185684639150706,0,11800781197829⟩,
  ⟨190577522425304,0,12152983441951⟩,
  ⟨192029478786487,0,12584019299509⟩,
  ⟨205862978640673,0,12917073634193⟩,
  ⟨211327241126986,0,13258687896910⟩,
  ⟨212029847702314,0,13688148129845⟩,
  ⟨218977248914998,0,14130235507622⟩,
  ⟨233472460439347,0,14466877099522⟩,
  ⟨230200051882824,0,14954034130304⟩,
  ⟨250229440153674,0,15259569197912⟩,
  ⟨239699094880427,0,15823652273427⟩,
  ⟨261378236222391,0,16201837833092⟩,
  ⟨256553132823094,0,16767643448777⟩,
  ⟨270749989740204,0,17268733647772⟩,
  ⟨283606570832520,0,17707937435309⟩,
  ⟨282483185793416,0,18292771113407⟩,
  ⟨315431887484044,0,18515964541749⟩,
  ⟨295827032807811,0,19120163395678⟩,
  ⟨329407170088117,0,19358159702679⟩,
  ⟨316843055622141,0,19867898719227⟩,
  ⟨341189435249651,0,20132942940136⟩,
  ⟨340735166885703,0,20482262392340⟩,
  ⟨349199781133504,0,20796471133123⟩,
  ⟨345967500152782,0,21254035330597⟩,
  ⟨358075409635696,0,21649151884065⟩,
  ⟨357933889002366,0,22161262285851⟩,
  ⟨373857194750995,0,22565222388984⟩,
  ⟨376580728195416,0,23042533272956⟩,
  ⟨388746585973225,0,23462194771987⟩,
  ⟨396397920035115,0,23880284866513⟩,
  ⟨409969940937554,0,24200852393281⟩,
  ⟨415777126639274,0,24520823626179⟩,
  ⟨416029997850132,0,24929611165228⟩,
  ⟨423567215934253,0,25335510923935⟩,
  ⟨429420044676390,0,25764852084490⟩,
  ⟨429613056162112,0,26315727590274⟩,
  ⟨445097631262804,0,26776783483211⟩,
  ⟨448396549163536,0,27318485959569⟩,
  ⟨475545509293723,0,27579570443092⟩,
  ⟨455678020598396,0,28236897013692⟩,
  ⟨489602595936530,0,28537889760626⟩,
  ⟨476586759427501,0,29136200345524⟩,
  ⟨501525561406556,0,29505975261860⟩,
  ⟨492425493237304,0,30129879479217⟩,
  ⟨512228861328126,0,30615508016277⟩,
  ⟨517732640881146,0,31153354845499⟩,
  ⟨526252274254235,0,31709937312672⟩,
  ⟨538685541961659,0,32227571662130⟩,
  ⟨561723879394546,0,32523900864125⟩,
  ⟨562985076203874,0,32885919240743⟩,
  ⟨569199900060493,0,33252800632240⟩,
  ⟨576787016314107,0,33603823133307⟩,
  ⟨582574404833958,0,33963410416622⟩,
  ⟨590722092021039,0,34295979698527⟩,
  ⟨587905453087162,0,34770531012822⟩,
  ⟨607337110705361,0,35069441456780⟩,
  ⟨597590674484772,0,35612332936412⟩,
  ⟨618241738380627,0,35979756395682⟩,
  ⟨614764933271309,0,36509928683600⟩,
  ⟨627193530135988,0,36993560718580⟩,
  ⟨642369140805261,0,37372834140017⟩,
  ⟨630335553042281,0,38056309325146⟩,
  ⟨653986159944549,0,38556751388178⟩,
  ⟨654444380400591,0,39195092429897⟩,
  ⟨677449992917258,0,39647700023781⟩,
  ⟨686622960108514,0,40083758738612⟩,
  ⟨690330544119981,0,40586615402724⟩,
  ⟨709074696236090,0,40933137677125⟩,
  ⟨692361054116603,0,41649838065377⟩,
  ⟨730018289683143,0,41967237992693⟩,
  ⟨719976013530304,0,42538758482017⟩,
  ⟨748883916681569,0,42809947772253⟩,
  ⟨718840765007779,0,43644436399554⟩,
  ⟨766110472120946,0,43958781287795⟩,
  ⟨727723970988923,0,44983524710236⟩,
  ⟨785935775752232,0,45366874210752⟩,
  ⟨780412097374122,0,45950610314290⟩,
  ⟨811262823115906,0,46206225839149⟩,
  ⟨802278264766025,0,46680964554288⟩,
  ⟨821930144569148,0,46976564835062⟩,
  ⟨819763744827347,0,47392926483509⟩,
  ⟨830473777275610,0,47757424861372⟩,
  ⟨824296685540183,0,48327375860799⟩,
  ⟨848135494373531,0,48678299588553⟩,
  ⟨832609187706845,0,49381528699634⟩,
  ⟨860840409564794,0,49833578812998⟩,
  ⟨878897823521582,0,50125620669648⟩,
  ⟨870953674070057,0,50630580314544⟩,
  ⟨889241083186811,0,50987182935107⟩,
  ⟨888864153197625,0,51453394864692⟩,
  ⟨905096192527705,0,51793151558833⟩,
  ⟨907414829471862,0,52194149923141⟩,
  ⟨920111699053296,0,52506778948354⟩,
  ⟨919197771733382,0,52924912002175⟩,
  ⟨928265217398843,0,53318189399599⟩,
  ⟨955717747673648,0,53382861359584⟩,
  ⟨927583281739478,0,53920090758503⟩,
  ⟨972349794440029,0,53891249455486⟩,
  ⟨945115023685208,0,54293305366994⟩,
  ⟨988701608281695,0,54109077759319⟩,
  ⟨963014284220728,0,54285676395561⟩,
  ⟨1020309135448225,0,53589435099945⟩,
  ⟨953037199412164,0,53776090461023⟩,
  ⟨1049131541754539,0,52467027340762⟩,
  ⟨930975027207162,0,52683663871835⟩,
  ⟨1109540947925033,0,50083099384221⟩,
  ⟨883224986327826,0,50377789748545⟩,
  ⟨1187901657274982,0,45843895525945⟩,
  ⟨804063400295105,0,46184649060975⟩,
  ⟨1346802097973633,0,37870481079102⟩,
  ⟨674357904296875,0,37988396484375⟩,
  ⟨1564120781250000,0,23789531250000⟩,
  ⟨405087500000000,0,24162500000000⟩,
  ⟨1933000000000000,0,0⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real1 (x:ℝ) (lo:(-31/40:ℝ)≤x) (hi:x≤(-3/4:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-762500000000,0,12500000000⟩
  have hv : valid z 0 cell1=true := by decide
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 cell1 hv inBox)
  change (2623556163012:ℝ)/scale-1244673800099/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
private def cell2 : List Ball := [
  ⟨2475413422472,0,2057526392221⟩,
  ⟨6240809072452,0,2535341553879⟩,
  ⟨9323021969032,0,3069688006203⟩,
  ⟨13347555904784,0,3647998811443⟩,
  ⟨24348198752022,0,4052391790189⟩,
  ⟨17450760342038,0,4821497042183⟩,
  ⟨35240330562706,0,5253985037486⟩,
  ⟨35530578534199,0,5820960765507⟩,
  ⟨43406098573518,0,6314411068224⟩,
  ⟨40819174381354,0,7058575611586⟩,
  ⟨52663207749856,0,7655993890452⟩,
  ⟨61154196207095,0,8169518647032⟩,
  ⟨57718350059179,0,8968746527402⟩,
  ⟨70733310263202,0,9600551694428⟩,
  ⟨77609227223169,0,10213761351797⟩,
  ⟨84676927968043,0,10795784203461⟩,
  ⟨91480099354423,0,11345042292800⟩,
  ⟨90372276752520,0,12114313831982⟩,
  ⟨100176169996524,0,12813212776091⟩,
  ⟨111481144832381,0,13368245540374⟩,
  ⟨112439800231199,0,14076334046124⟩,
  ⟨119393378991449,0,14788666095116⟩,
  ⟨126353960011795,0,15506422793094⟩,
  ⟨133304882742352,0,16231734299380⟩,
  ⟨131993265182963,0,17242536893074⟩,
  ⟨150354116989017,0,17978245291131⟩,
  ⟨166408114497908,0,18424056571577⟩,
  ⟨152540531727023,0,19480724371201⟩,
  ⟨179944094169623,0,19976162689279⟩,
  ⟨175249525283279,0,20793232742928⟩,
  ⟨190000654781684,0,21390955164514⟩,
  ⟨194481855473539,0,22038545036900⟩,
  ⟨196576751070981,0,22832168346833⟩,
  ⟨210238964040026,0,23434925661109⟩,
  ⟨216222118565482,0,24039163595961⟩,
  ⟨216245353702783,0,24844039671187⟩,
  ⟨224489167306506,0,25642413984698⟩,
  ⟨237945976128957,0,26258352775298⟩,
  ⟨235936584649715,0,27146584212073⟩,
  ⟨255259883241773,0,27686782841370⟩,
  ⟨245158781735485,0,28743751063976⟩,
  ⟨267367197606227,0,29412761498426⟩,
  ⟨261562486060376,0,30498265795887⟩,
  ⟨277844846813274,0,31402859500739⟩,
  ⟨288489866464450,0,32254150452170⟩,
  ⟨290358804876621,0,33326907107005⟩,
  ⟨320884407066729,0,33739729240448⟩,
  ⟨303607714390718,0,34866048507572⟩,
  ⟨335713497392113,0,35297614763691⟩,
  ⟨324533107045361,0,36245716116742⟩,
  ⟨348230197178813,0,36719948249695⟩,
  ⟨348648003891292,0,37338330869882⟩,
  ⟨356347580839597,0,37906188465189⟩,
  ⟨354003336772969,0,38741473394485⟩,
  ⟨365512638933836,0,39471543228185⟩,
  ⟨366189463539537,0,40422408852928⟩,
  ⟨381807636497190,0,41169623920663⟩,
  ⟨385092915176290,0,42056401388340⟩,
  ⟨397113220446497,0,42838094502902⟩,
  ⟨405361075246211,0,43605423495661⟩,
  ⟨418812310005226,0,44180154327373⟩,
  ⟨425086468958309,0,44737323471220⟩,
  ⟨424708318678195,0,45492820672353⟩,
  ⟨433505767340421,0,46206901985122⟩,
  ⟨437923079530454,0,47011766662480⟩,
  ⟨440106097199374,0,48012152309993⟩,
  ⟨453646762483622,0,48894644330536⟩,
  ⟨459797568988107,0,49866273474443⟩,
  ⟨484417146223301,0,50341126425147⟩,
  ⟨467010832795447,0,51554474140347⟩,
  ⟨499295403040763,0,52096118752436⟩,
  ⟨487868409598947,0,53199211349948⟩,
  ⟨511905641932487,0,53868760402180⟩,
  ⟨503578424920707,0,55039066372215⟩,
  ⟨523340103557645,0,55940751711031⟩,
  ⟨529186064058421,0,56948133479427⟩,
  ⟨537674394402178,0,58008364825830⟩,
  ⟨550793938755617,0,58984688475919⟩,
  ⟨574077325854322,0,59510340439413⟩,
  ⟨575065757442314,0,60178262004472⟩,
  ⟨581978265596808,0,60838407152735⟩,
  ⟨588995495728541,0,61484693012694⟩,
  ⟨595868281753736,0,62117314625133⟩,
  ⟨602940301029329,0,62725076132532⟩,
  ⟨601461653752650,0,63584713051620⟩,
  ⟨620052891375655,0,64111187689638⟩,
  ⟨610961529137028,0,65116199281616⟩,
  ⟨631777201190306,0,65762359002477⟩,
  ⟨627893515599578,0,66753361483316⟩,
  ⟨641526185379893,0,67620275798424⟩,
  ⟨655825951200148,0,68299502691226⟩,
  ⟨644377998344623,0,69586736976813⟩,
  ⟨668444140214313,0,70500844628606⟩,
  ⟨668352910049224,0,71722695836499⟩,
  ⟨693306330966588,0,72520050083111⟩,
  ⟨700267129701258,0,73351162454105⟩,
  ⟨707217752136196,0,74227624867599⟩,
  ⟨722458272915592,0,74888224059612⟩,
  ⟨709712727012977,0,76193874512382⟩,
  ⟨743844514464859,0,76797015534346⟩,
  ⟨738145497289849,0,77791170802798⟩,
  ⟨762557934772622,0,78302963244643⟩,
  ⟨737161469279142,0,79831902016885⟩,
  ⟨780466938925322,0,80426971391668⟩,
  ⟨745562842861625,0,82383867093502⟩,
  ⟨801982285708104,0,83112413267732⟩,
  ⟨798645123161236,0,84195046918267⟩,
  ⟨828075692191399,0,84657539484642⟩,
  ⟨820585252149794,0,85523877574529⟩,
  ⟨839192755655456,0,86058744910856⟩,
  ⟨838354819785578,0,86799832554955⟩,
  ⟨847786455468168,0,87473561557667⟩,
  ⟨843053164871493,0,88529643247838⟩,
  ⟨866133565694493,0,89168405473967⟩,
  ⟨850850254214492,0,90529532158138⟩,
  ⟨880206545911046,0,91365824680482⟩,
  ⟨897646143570971,0,91899561454943⟩,
  ⟨890143250246936,0,92861306931692⟩,
  ⟨908767930693882,0,93522811552459⟩,
  ⟨907906302491197,0,94433538653571⟩,
  ⟨925646479322487,0,95056502227345⟩,
  ⟨926004856106914,0,95875174432895⟩,
  ⟨942062267438740,0,96431490329234⟩,
  ⟨936465838015531,0,97359792505127⟩,
  ⟨952460913082026,0,98064359570768⟩,
  ⟨971778050921343,0,98359877730312⟩,
  ⟨953409584936078,0,99366184142545⟩,
  ⟨987021262157134,0,99587536784821⟩,
  ⟨973763776334987,0,100324589835261⟩,
  ⟨1000325825744846,0,100421925588852⟩,
  ⟨996791964489867,0,100669501968806⟩,
  ⟨1026493842082942,0,100009541222309⟩,
  ⟨993801597126976,0,100219335058845⟩,
  ⟨1047170210859343,0,98720106383147⟩,
  ⟨981834191918147,0,98899002113590⟩,
  ⟨1096780424940487,0,95305988653437⟩,
  ⟨946509758702777,0,95524326247822⟩,
  ⟨1162055505237549,0,88630584822511⟩,
  ⟨881302751396484,0,88797354716798⟩,
  ⟨1309927239453125,0,74732231640625⟩,
  ⟨760100359375000,0,74306296875000⟩,
  ⟨1526758125000000,0,48183125000000⟩,
  ⟨477575000000000,0,48325000000000⟩,
  ⟨1933000000000000,0,0⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real2 (x:ℝ) (lo:(-3/4:ℝ)≤x) (hi:x≤(-7/10:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-725000000000,0,25000000000⟩
  have hv : valid z 0 cell2=true := by decide
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 cell2 hv inBox)
  change (2475413422472:ℝ)/scale-2057526392221/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
private def cell3 : List Ball := [
  ⟨2417150246325,0,1473141340768⟩,
  ⟨6789407042482,0,1862008806722⟩,
  ⟨9200878455582,0,2331409779045⟩,
  ⟨14517217102842,0,2812113359248⟩,
  ⟨24418937625420,0,3145199883731⟩,
  ⟨18638610925303,0,3827478015139⟩,
  ⟨36090946777329,0,4178863351008⟩,
  ⟨36902301070624,0,4651865463203⟩,
  ⟨44589183599076,0,5053051247465⟩,
  ⟨42090098371740,0,5715426840243⟩,
  ⟨54681335745570,0,6211990638004⟩,
  ⟨62694317413971,0,6635189575220⟩,
  ⟨59712122349672,0,7346266452111⟩,
  ⟨73019078000486,0,7886842145855⟩,
  ⟨79971736295577,0,8410783912093⟩,
  ⟨87449279562108,0,8892217032914⟩,
  ⟨94149215463544,0,9340695209036⟩,
  ⟨93112273387342,0,10018411963360⟩,
  ⟨103537372759493,0,10614253777674⟩,
  ⟨114759447763714,0,11064667976544⟩,
  ⟨115911929238942,0,11666956779386⟩,
  ⟨123093438164530,0,12270886893246⟩,
  ⟨130231943459956,0,12878697581066⟩,
  ⟨137434157837102,0,13489776621625⟩,
  ⟨135653099500589,0,14426355905871⟩,
  ⟨156069482221349,0,15035169786195⟩,
  ⟨170267433746150,0,15397834203629⟩,
  ⟨158122320376074,0,16349680277466⟩,
  ⟨185003969813224,0,16749401474478⟩,
  ⟨180734859535964,0,17472899980111⟩,
  ⟨195948356243017,0,17963130105764⟩,
  ⟨200076509269604,0,18516024820033⟩,
  ⟨202849615896883,0,19206834889444⟩,
  ⟨216519087560174,0,19705511000627⟩,
  ⟨222934685096039,0,20188776961750⟩,
  ⟨222318985042905,0,20901146193824⟩,
  ⟨232120022158659,0,21568779485510⟩,
  ⟨244266633839024,0,22088733770762⟩,
  ⟨244049431349594,0,22839282838603⟩,
  ⟨262148990593194,0,23265082962532⟩,
  ⟨253112606528601,0,24196096856166⟩,
  ⟨275388731068740,0,24730540827781⟩,
  ⟨269053731750015,0,25720282191472⟩,
  ⟨287327804814793,0,26481552958717⟩,
  ⟨295810659533640,0,27266123529108⟩,
  ⟨301021245135348,0,28200846286748⟩,
  ⟨328857414614299,0,28542015601986⟩,
  ⟨314285311682520,0,29549832585604⟩,
  ⟨344762501211082,0,29901100079038⟩,
  ⟨335166664872471,0,30745619224608⟩,
  ⟨358271607596339,0,31126898620998⟩,
  ⟨359597618375794,0,31624225945147⟩,
  ⟨366522046850676,0,32087392534113⟩,
  ⟨365152523184184,0,32797970649297⟩,
  ⟨376070336023431,0,33423160355301⟩,
  ⟨377673576261583,0,34259029926801⟩,
  ⟨393076183316173,0,34903036205566⟩,
  ⟨396924172864929,0,35685616977061⟩,
  ⟨409001225385291,0,36372266203468⟩,
  ⟨417775962392161,0,37039810205233⟩,
  ⟨431443018678280,0,37505335340394⟩,
  ⟨437862194550696,0,37941114966609⟩,
  ⟨437241193258228,0,38585835907361⟩,
  ⟨447050084061885,0,39156548294018⟩,
  ⟨450296171760171,0,39855920000019⟩,
  ⟨454376041836783,0,40709312791569⟩,
  ⟨466109567649210,0,41509390857626⟩,
  ⟨475393233112282,0,42320800042598⟩,
  ⟨497195210204026,0,42701313982138⟩,
  ⟨482673762660702,0,43763528450886⟩,
  ⟨513075907169331,0,44195186816645⟩,
  ⟨503591248638028,0,45150579429562⟩,
  ⟨526531483499218,0,45696131917259⟩,
  ⟨519212617038196,0,46736880701862⟩,
  ⟨538944271054525,0,47518962750712⟩,
  ⟨545267746585889,0,48410384408663⟩,
  ⟨553677412465349,0,49383498710041⟩,
  ⟨567885314866150,0,50266236911981⟩,
  ⟨591281015013111,0,50691730766646⟩,
  ⟨592176274054650,0,51267605593256⟩,
  ⟨599738853252371,0,51820191802780⟩,
  ⟨606312809996488,0,52374816504095⟩,
  ⟨614351392597796,0,52880045270214⟩,
  ⟨620220159114377,0,53392201846219⟩,
  ⟨620414579089812,0,54116910527104⟩,
  ⟨637904327274353,0,54527574778921⟩,
  ⟨629771367000958,0,55404700862709⟩,
  ⟨650709085924506,0,55909962449422⟩,
  ⟨646356909741473,0,56787199579835⟩,
  ⟨661693467049670,0,57492661290847⟩,
  ⟨674528196963452,0,58042080523943⟩,
  ⟨664402671165257,0,59188591064015⟩,
  ⟨688292339014434,0,59973260840934⟩,
  ⟨688455794052691,0,61088379985165⟩,
  ⟨714880305107125,0,61737674796409⟩,
  ⟨720177325767222,0,62476059503183⟩,
  ⟨730107665530041,0,63176239807045⟩,
  ⟨742062717733273,0,63749531233875⟩,
  ⟨733240418172929,0,64883601113644⟩,
  ⟨764088269373439,0,65401991970439⟩,
  ⟨762832193520831,0,66187410189168⟩,
  ⟨782470824413583,0,66608056541182⟩,
  ⟨762265445313211,0,67930600583358⟩,
  ⟨801088229165614,0,68433421220309⟩,
  ⟨770239660495386,0,70253471011319⟩,
  ⟨824830132599428,0,70903882423333⟩,
  ⟨823955359111959,0,71864283493619⟩,
  ⟨851917986500802,0,72237619758711⟩,
  ⟨846047427406219,0,72980620105078⟩,
  ⟨863633440879676,0,73413977261551⟩,
  ⟨864246754252332,0,74011154864632⟩,
  ⟨872227030737286,0,74579255851713⟩,
  ⟨869293287796614,0,75495605223995⟩,
  ⟨891417351412423,0,76014530626690⟩,
  ⟨876418738648262,0,77291517372119⟩,
  ⟨907527794595167,0,78004746438913⟩,
  ⟨923662526525678,0,78447404679672⟩,
  ⟨917536997739736,0,79298542480254⟩,
  ⟨935500744089280,0,79872891254316⟩,
  ⟨935554453201067,0,80691471320413⟩,
  ⟨953252661924345,0,81228792531863⟩,
  ⟨953699760112082,0,81980426470086⟩,
  ⟨970815170204323,0,82442924592825⟩,
  ⟨963236784882484,0,83374292815375⟩,
  ⟨983352911285209,0,83986385761778⟩,
  ⟨997995686984876,0,84337847981651⟩,
  ⟨985191574837221,0,85297226586743⟩,
  ⟨1013049518759672,0,85672840882500⟩,
  ⟨1007334046281967,0,86413556750643⟩,
  ⟨1024690301804494,0,86851856007899⟩,
  ⟨1034532886215564,0,87126476932156⟩,
  ⟨1046617946347313,0,87087183247818⟩,
  ⟨1037603042448425,0,87353010266581⟩,
  ⟨1059847344520852,0,86938323790799⟩,
  ⟨1035781711820960,0,87205401421821⟩,
  ⟨1098101167672652,0,85361246042863⟩,
  ⟨1014664936781256,0,85706603747615⟩,
  ⟨1147163056620361,0,81467896188722⟩,
  ⟨968647323525391,0,81788161572266⟩,
  ⟨1277559520703125,0,71213105078125⟩,
  ⟨864356265625000,0,70863140625000⟩,
  ⟨1485398125000000,0,48183125000000⟩,
  ⟨574225000000000,0,48325000000000⟩,
  ⟨1933000000000000,0,0⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real3 (x:ℝ) (lo:(-7/10:ℝ)≤x) (hi:x≤(-13/20:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-675000000000,0,25000000000⟩
  have hv : valid z 0 cell3=true := by decide
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 cell3 hv inBox)
  change (2417150246325:ℝ)/scale-1473141340768/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
private def cell4 : List Ball := [
  ⟨2479936532837,0,1124157124806⟩,
  ⟨7232101547461,0,1451314747875⟩,
  ⟨9228637524062,0,1877844322727⟩,
  ⟨15634179961501,0,2287676651829⟩,
  ⟨24585312061598,0,2573913615828⟩,
  ⟨19863500701444,0,3195886305063⟩,
  ⟨37018398877689,0,3492963589416⟩,
  ⟨38370561795698,0,3897999299266⟩,
  ⟨45807101126883,0,4235110417067⟩,
  ⟨43508638196988,0,4842145326372⟩,
  ⟨56786178884819,0,5265370545002⟩,
  ⟨64342113784289,0,5625873385222⟩,
  ⟨61852617945137,0,6276242979373⟩,
  ⟨75435811287781,0,6754381072581⟩,
  ⟨82502701939551,0,7218174652449⟩,
  ⟨90395676896719,0,7628127276970⟩,
  ⟨96966916965249,0,8006083619750⟩,
  ⟨96052932855601,0,8622708151322⟩,
  ⟨107115307431038,0,9145885331608⟩,
  ⟨118215508110339,0,9523842505922⟩,
  ⟨119655187023458,0,10049942815899⟩,
  ⟨126951700762468,0,10578692764364⟩,
  ⟨134477278780051,0,11102708915173⟩,
  ⟨141636353951918,0,11633538563653⟩,
  ⟨139781833676931,0,12521527264198⟩,
  ⟨161949066116910,0,13035077863499⟩,
  ⟨174481494212944,0,13343139243346⟩,
  ⟨164029609259289,0,14219075402866⟩,
  ⟨190352625185137,0,14554245804979⟩,
  ⟨186635799703781,0,15212847403667⟩,
  ⟨202182720473951,0,15628122141258⟩,
  ⟨206107647241679,0,16116047631101⟩,
  ⟨209427764413314,0,16739005416565⟩,
  ⟨223315576938698,0,17163255373995⟩,
  ⟨229895076898083,0,17562889925449⟩,
  ⟨228967876963067,0,18213373848264⟩,
  ⟨240051396859093,0,18787829118133⟩,
  ⟨251117765025451,0,19245976911532⟩,
  ⟨252611575959278,0,19893365403922⟩,
  ⟨269421478465156,0,20242812988142⟩,
  ⟨261725634455751,0,21076418656534⟩,
  ⟨283638984870798,0,21516067745789⟩,
  ⟨277377624206723,0,22433272524032⟩,
  ⟨296995801269244,0,23089811526616⟩,
  ⟨304006717969209,0,23830220888285⟩,
  ⟨311989251249266,0,24662291703158⟩,
  ⟨337617198001175,0,24956710389428⟩,
  ⟨325412483198120,0,25879074322268⟩,
  ⟨354540026883008,0,26177805615680⟩,
  ⟨346335956987187,0,26952933370769⟩,
  ⟨369062468820501,0,27271341000394⟩,
  ⟨371100049887199,0,27682830389558⟩,
  ⟨377439920180481,0,28072049823146⟩,
  ⟨376896127711231,0,28691764046715⟩,
  ⟨387366195662031,0,29242475623328⟩,
  ⟨389814086940751,0,29995574538167⟩,
  ⟨405097460894798,0,30566366178148⟩,
  ⟨409444062568323,0,31277330175292⟩,
  ⟨421689499890684,0,31900142581576⟩,
  ⟨430896800174906,0,32504188580311⟩,
  ⟨444965119720150,0,32892400903548⟩,
  ⟨451255808447760,0,33247701065159⟩,
  ⟨450790706483584,0,33812205235491⟩,
  ⟨461134869626265,0,34282820761282⟩,
  ⟨463784208597976,0,34904946994357⟩,
  ⟨469145266243239,0,35655869751192⟩,
  ⟨479767574010817,0,36402585232186⟩,
  ⟨491571881582693,0,37097366450182⟩,
  ⟨511084989467692,0,37415756482291⟩,
  ⟨499064016851693,0,38367932401535⟩,
  ⟨527897573037291,0,38723835500926⟩,
  ⟨520163883140335,0,39568828342180⟩,
  ⟨542137786975464,0,40023667181220⟩,
  ⟨535779540839258,0,40967967169596⟩,
  ⟨555552734657187,0,41660228927948⟩,
  ⟨562315624548501,0,42465135868053⟩,
  ⟨570695000722398,0,43381170538450⟩,
  ⟨586087998844163,0,44198416257454⟩,
  ⟨609459201849339,0,44556824940339⟩,
  ⟨610465277041057,0,45069527714325⟩,
  ⟨618455556734309,0,45550982763025⟩,
  ⟨624871109225106,0,46044930819071⟩,
  ⟨633806225239831,0,46461192597037⟩,
  ⟨638710039616270,0,46912987087123⟩,
  ⟨640463936613968,0,47540597956574⟩,
  ⟨656857701417651,0,47875623724819⟩,
  ⟨649827677731758,0,48661433510038⟩,
  ⟨670675715629188,0,49068524029704⟩,
  ⟨666118854993299,0,49870081007493⟩,
  ⟨683009832010721,0,50453592626498⟩,
  ⟨694384268782846,0,50913824472194⟩,
  ⟨685785169947447,0,51952608036165⟩,
  ⟨709143728084085,0,52652330513942⟩,
  ⟨710170035065464,0,53689353288161⟩,
  ⟨737327943895258,0,54240237985813⟩,
  ⟨741875289767587,0,54912854987112⟩,
  ⟨753799536371861,0,55489025504330⟩,
  ⟨763520741805023,0,56001549168006⟩,
  ⟨757566813111964,0,57019044369547⟩,
  ⟨786293099020858,0,57479564452346⟩,
  ⟨788331041566628,0,58109674481814⟩,
  ⟨804270333493396,0,58466024837658⟩,
  ⟨788367466410566,0,59625904888297⟩,
  ⟨823412053743094,0,60062466991875⟩,
  ⟨796140714011050,0,61782998679382⟩,
  ⟨849374857582320,0,62382503445883⟩,
  ⟨850600227868288,0,63257688844885⟩,
  ⟨877439635410739,0,63571843014793⟩,
  ⟨872896583342818,0,64229889894187⟩,
  ⟨889765466651491,0,64593466504460⟩,
  ⟨891575253357615,0,65083207954644⟩,
  ⟨898279594627816,0,65578797059920⟩,
  ⟨897152648595495,0,66384585915434⟩,
  ⟨918155762247208,0,66816449014236⟩,
  ⟨903750780404468,0,68034891544805⟩,
  ⟨936398751352851,0,68653727324589⟩,
  ⟨951361997835438,0,69030272890311⟩,
  ⟨946620803463299,0,69791927390350⟩,
  ⟨963806714458722,0,70302706967509⟩,
  ⟨965109256866045,0,71038423916703⟩,
  ⟨982225189014328,0,71511991063607⟩,
  ⟨983639697577076,0,72186151729506⟩,
  ⟨1000576483876678,0,72571907127059⟩,
  ⟨992677625797315,0,73469179203270⟩,
  ⟨1014915798724296,0,73994283438711⟩,
  ⟨1027334722041126,0,74324485211819⟩,
  ⟨1017064444734198,0,75227498605328⟩,
  ⟨1043096888425284,0,75615502145684⟩,
  ⟨1039844978519545,0,76337504127223⟩,
  ⟨1054648034368728,0,76878928104622⟩,
  ⟨1069363145010035,0,77145922275955⟩,
  ⟨1074618967983944,0,77354535502086⟩,
  ⟨1075809651225689,0,77629683417604⟩,
  ⟨1083504558038898,0,77757029948663⟩,
  ⟨1080792707137763,0,78057249646489⟩,
  ⟨1113931668579579,0,77244550664613⟩,
  ⟨1070509330272674,0,77664334473531⟩,
  ⟨1149585071563721,0,75268781052980⟩,
  ⟨1042263885498047,0,75711052177735⟩,
  ⟨1261977783203125,0,67940934765625⟩,
  ⟨958435546875000,0,67661609375000⟩,
  ⟨1453703125000000,0,48183125000000⟩,
  ⟨670875000000000,0,48325000000000⟩,
  ⟨1933000000000000,0,0⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real4 (x:ℝ) (lo:(-13/20:ℝ)≤x) (hi:x≤(-3/5:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-625000000000,0,25000000000⟩
  have hv : valid z 0 cell4=true := by decide
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 cell4 hv inBox)
  change (2479936532837:ℝ)/scale-1124157124806/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
private def cell5 : List Ball := [
  ⟨2729691322320,0,1832788830502⟩,
  ⟨7764197595782,0,2407631584520⟩,
  ⟨9519640734941,0,3219415912954⟩,
  ⟨17237016845561,0,3929275117792⟩,
  ⟨25023605735343,0,4463491385040⟩,
  ⟨21775262299376,0,5624547116785⟩,
  ⟨38590432182952,0,6158375846061⟩,
  ⟨40744668758270,0,6868570680244⟩,
  ⟨47736965894054,0,7469537309235⟩,
  ⟨45932789283538,0,8621496408430⟩,
  ⟨60122201302658,0,9358977238827⟩,
  ⟨67050543086077,0,10010750140871⟩,
  ⟨65362648934405,0,11237696156917⟩,
  ⟨79340638301081,0,12117773736436⟩,
  ⟨86653384907126,0,12975174151799⟩,
  ⟨95175663805225,0,13693984935895⟩,
  ⟨101498793081409,0,14365075469706⟩,
  ⟨100911285306529,0,15532518673965⟩,
  ⟨112888572169948,0,16480150109112⟩,
  ⟨123838959691004,0,17147003540935⟩,
  ⟨125747346016356,0,18099393733528⟩,
  ⟨133186643606625,0,19066769255327⟩,
  ⟨141478829806136,0,19988046275032⟩,
  ⟨148220309443390,0,20961718004769⟩,
  ⟨146872164648382,0,22696849620582⟩,
  ⟨171141518821124,0,23566289465876⟩,
  ⟨181560874870683,0,24147076203901⟩,
  ⟨173525682053304,0,25784653502058⟩,
  ⟨199044214448538,0,26387404632718⟩,
  ⟨196283246457203,0,27622070516429⟩,
  ⟨212212279168722,0,28352427596654⟩,
  ⟨215977674238688,0,29255906474532⟩,
  ⟨220040592293295,0,30423128099778⟩,
  ⟨234471650375828,0,31165909301643⟩,
  ⟨240960635680313,0,31863129196045⟩,
  ⟨240071571490340,0,33099251035880⟩,
  ⟨252597142744837,0,34115656497729⟩,
  ⟨262550649554841,0,34980206699977⟩,
  ⟨266271546263925,0,36111048977967⟩,
  ⟨281324461338318,0,36741376518418⟩,
  ⟨275773706657604,0,38254485309229⟩,
  ⟨296775078804356,0,39026218948351⟩,
  ⟨291318038537534,0,40767195035790⟩,
  ⟨312149020840848,0,41932906656244⟩,
  ⟨317910871198459,0,43395605160534⟩,
  ⟨329252961457347,0,44888261812777⟩,
  ⟨352267342804823,0,45458157787558⟩,
  ⟨343150285809412,0,47167739161811⟩,
  ⟨370635843982888,0,47726578271110⟩,
  ⟨364298465485658,0,49186091661377⟩,
  ⟨386730062753350,0,49749314206181⟩,
  ⟨389581704084818,0,50450381669899⟩,
  ⟨395305992573059,0,51141803402076⟩,
  ⟨395807286230801,0,52252398484225⟩,
  ⟨405804934125816,0,53270252963223⟩,
  ⟨409445574316699,0,54663290412312⟩,
  ⟨424644410333274,0,55718449826080⟩,
  ⟨429737435757683,0,57052630063659⟩,
  ⟨442295571349667,0,58229752493625⟩,
  ⟨452189870273333,0,59367098299929⟩,
  ⟨466927508593940,0,60034538117052⟩,
  ⟨472859075283745,0,60652640588106⟩,
  ⟨472983499484100,0,61672442689835⟩,
  ⟨483666364574364,0,62481874101861⟩,
  ⟨486061155319338,0,63631360559822⟩,
  ⟨492616081237568,0,65000927496572⟩,
  ⟨502516215931695,0,66458527833311⟩,
  ⟨517243243760554,0,67660609408804⟩,
  ⟨534103193162629,0,68259082917786⟩,
  ⟨525266921522493,0,69992894736102⟩,
  ⟨552241960868195,0,70634661154486⟩,
  ⟨546832798421464,0,72155035389020⟩,
  ⟨567576730142792,0,72960331469799⟩,
  ⟨562587763376742,0,74718238834935⟩,
  ⟨582567702951379,0,75983089478942⟩,
  ⟨589876903724765,0,77482073821171⟩,
  ⟨598405629591336,0,79269653902672⟩,
  ⟨615626128015752,0,80813912503140⟩,
  ⟨638861585425906,0,81451388719740⟩,
  ⟨640251662861990,0,82398009294399⟩,
  ⟨648633340250928,0,83277237136419⟩,
  ⟨655212108634676,0,84194386174475⟩,
  ⟨665068893391498,0,84901569174833⟩,
  ⟨668965648379095,0,85755477926463⟩,
  ⟨672789730219828,0,86859985692452⟩,
  ⟨687655035963949,0,87462056490424⟩,
  ⟨682445389156457,0,88899645054334⟩,
  ⟨702826565170079,0,89597194659716⟩,
  ⟨698497154236220,0,91120561579841⟩,
  ⟨717277901388691,0,92094444184010⟩,
  ⟨726767452020562,0,92926785971636⟩,
  ⟨720422814508070,0,94842742077052⟩,
  ⟨742867609985327,0,96165602629641⟩,
  ⟨745695254572133,0,98134733168389⟩,
  ⟨773281355323395,0,99117775670364⟩,
  ⟨777670263048372,0,100390437529908⟩,
  ⟨791508612639324,0,101358344829902⟩,
  ⟨799075249746684,0,102340970570945⟩,
  ⟨796226818642392,0,104216049398041⟩,
  ⟨823223966104741,0,105091418488005⟩,
  ⟨828683697991380,0,106095389314059⟩,
  ⟨840575094561128,0,106777724310003⟩,
  ⟨829863464434313,0,108807585147144⟩,
  ⟨860248246483067,0,109658621371650⟩,
  ⟨837730460939878,0,112953497207759⟩,
  ⟨889580980109312,0,114124080337154⟩,
  ⟨893489127073978,0,115749373305758⟩,
  ⟨919110678047312,0,116323065672320⟩,
  ⟨916162403550341,0,117524909158003⟩,
  ⟨932431993544834,0,118172182467935⟩,
  ⟨935578193554848,0,118988787983653⟩,
  ⟨940766920809368,0,119917403238640⟩,
  ⟨942241962164786,0,121342175217334⟩,
  ⟨961378250609480,0,122122104478100⟩,
  ⟨948403180710036,0,124503242404329⟩,
  ⟨982903307799935,0,125596795023886⟩,
  ⟨996539440363754,0,126283038342830⟩,
  ⟨993564653884084,0,127674676081042⟩,
  ⟨1009882447483484,0,128634256178112⟩,
  ⟨1012941004575483,0,129978676582228⟩,
  ⟨1029198173499121,0,130864613178785⟩,
  ⟨1032366957274326,0,132077108858446⟩,
  ⟨1048423714046680,0,132759871926853⟩,
  ⟨1041047792642400,0,134512470491221⟩,
  ⟨1065367649741091,0,135406813340276⟩,
  ⟨1075695182288926,0,136036757043048⟩,
  ⟨1067826941292862,0,137742349964008⟩,
  ⟨1093041924922069,0,138483756196507⟩,
  ⟨1090832863778057,0,139903521679339⟩,
  ⟨1105758429494441,0,141026000341027⟩,
  ⟨1122257400919199,0,141521883825111⟩,
  ⟨1124986543783275,0,142120927726578⟩,
  ⟨1130933556757682,0,142623749814489⟩,
  ⟨1131029896804214,0,143453758290462⟩,
  ⟨1141763823992338,0,143942611818074⟩,
  ⟨1154974865468477,0,143656447574415⟩,
  ⟨1141863880966406,0,144272089210157⟩,
  ⟨1176611125515625,0,142402554890625⟩,
  ⟨1135252499062500,0,142733216562500⟩,
  ⟨1264995456250000,0,132472406250000⟩,
  ⟨1083644625000000,0,130483625000000⟩,
  ⟨1424282500000000,0,98782500000000⟩,
  ⟨815850000000000,0,96650000000000⟩,
  ⟨1933000000000000,0,0⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real5 (x:ℝ) (lo:(-3/5:ℝ)≤x) (hi:x≤(-1/2:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-550000000000,0,50000000000⟩
  have hv : valid z 0 cell5=true := by decide
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 cell5 hv inBox)
  change (2729691322320:ℝ)/scale-1832788830502/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
private def cell6 : List Ball := [
  ⟨3237649079449,0,1298154845958⟩,
  ⟨8360779823446,0,1760231709570⟩,
  ⟨10309378170120,0,2489525602128⟩,
  ⟨19312492955289,0,3047801908727⟩,
  ⟨25972237877135,0,3498380029740⟩,
  ⟨24506138050811,0,4546146254398⟩,
  ⟨41097470998197,0,4982545408975⟩,
  ⟨44227842226228,0,5542306595326⟩,
  ⟨50604795052827,0,6024133685368⟩,
  ⟨49767122104829,0,7071555160252⟩,
  ⟨64961950878157,0,7646915232686⟩,
  ⟨71195664715207,0,8174263993851⟩,
  ⟨70676300632873,0,9280897924413⟩,
  ⟨85163776371393,0,10045418211685⟩,
  ⟨92969385841348,0,10793897839234⟩,
  ⟨102290253685893,0,11358770309878⟩,
  ⟨108243880698015,0,11893152549954⟩,
  ⟨108346931782189,0,12951611921688⟩,
  ⟨121451262706246,0,13758097572750⟩,
  ⟨132330527319453,0,14283142413553⟩,
  ⟨134821050401215,0,15084179786984⟩,
  ⟨142619887997301,0,15906370774237⟩,
  ⟨151955804450442,0,16617161103429⟩,
  ⟨157875990110130,0,17446723195844⟩,
  ⟨158053355310823,0,19088110860605⟩,
  ⟨184325877087061,0,19743634012503⟩,
  ⟨192609162028753,0,20226351822130⟩,
  ⟨187535195491659,0,21699184095092⟩,
  ⟨212144010018536,0,22183967188329⟩,
  ⟨210791088847697,0,23288825491887⟩,
  ⟨227130913671784,0,23864559616595⟩,
  ⟨230820191840480,0,24647100049142⟩,
  ⟨235955129243377,0,25698687173945⟩,
  ⟨251210823903606,0,26276291957527⟩,
  ⟨257309280214208,0,26821655893632⟩,
  ⟨257090488412871,0,27934262945976⟩,
  ⟨270910025749176,0,28777523317034⟩,
  ⟨280199942779610,0,29535052356106⟩,
  ⟨286222349378645,0,30447869774347⟩,
  ⟨299505890269678,0,30945150521725⟩,
  ⟨296653577178493,0,32224943325600⟩,
  ⟨316325384047793,0,32817348246420⟩,
  ⟨312610257671571,0,34373670725681⟩,
  ⟨334199427396509,0,35327398711710⟩,
  ⟨339556828007757,0,36699114622642⟩,
  ⟨354318159982763,0,37966413247007⟩,
  ⟨374848533371638,0,38447973156849⟩,
  ⟨369225481396360,0,39973398174062⟩,
  ⟨395054485785866,0,40441347769536⟩,
  ⟨390990031586965,0,41783692380375⟩,
  ⟨413355485362300,0,42231836224519⟩,
  ⟨416987810305999,0,42764891418437⟩,
  ⟨422249310431114,0,43304851793761⟩,
  ⟨423890421264191,0,44220661461102⟩,
  ⟨433576841635131,0,45083638758690⟩,
  ⟨438718129699710,0,46295464547407⟩,
  ⟨453959711778423,0,47194957916970⟩,
  ⟨460089529381283,0,48380962895810⟩,
  ⟨473134379152704,0,49448487876349⟩,
  ⟨484145824105103,0,50482393342187⟩,
  ⟨499675946433104,0,50997192041062⟩,
  ⟨505164563481992,0,51477927733924⟩,
  ⟨506300970040018,0,52325758463846⟩,
  ⟨517108955466627,0,52940621381029⟩,
  ⟨519757876740829,0,53905455087974⟩,
  ⟨527204718353713,0,55090438340575⟩,
  ⟨537322848102859,0,56448591870862⟩,
  ⟨554838115326981,0,57413372209024⟩,
  ⟨569248632606710,0,57901881157375⟩,
  ⟨563891927540644,0,59414569560684⟩,
  ⟨589129049909681,0,59916234130399⟩,
  ⟨586379889089598,0,61194479351837⟩,
  ⟨605822468689783,0,61806711834695⟩,
  ⟨602616736244926,0,63351750044895⟩,
  ⟨623073919455719,0,64396108144216⟩,
  ⟨630946845653958,0,65697531723036⟩,
  ⟨640118120768982,0,67383251369172⟩,
  ⟨659737509402262,0,68792751798117⟩,
  ⟨682805534661640,0,69304950130069⟩,
  ⟨684876589640800,0,70122241296058⟩,
  ⟨693607578576000,0,70883724734516⟩,
  ⟨700872047608890,0,71680244708141⟩,
  ⟨711395449758022,0,72220944440478⟩,
  ⟨714676778315507,0,72974211049404⟩,
  ⟨720718270409985,0,73876595057808⟩,
  ⟨733959399088923,0,74357250206723⟩,
  ⟨731201335357949,0,75594366877650⟩,
  ⟨750663699204557,0,76122363834842⟩,
  ⟨747414001767652,0,77503327492918⟩,
  ⟨767968884960773,0,78209766489757⟩,
  ⟨775624700087171,0,78857062970796⟩,
  ⟨771945110917397,0,80519614849850⟩,
  ⟨793455309072452,0,81693698792453⟩,
  ⟨798988202061218,0,83488577378784⟩,
  ⟨826692884308404,0,84307866326726⟩,
  ⟨831793590425770,0,85436373610873⟩,
  ⟨847125354609399,0,86160211760805⟩,
  ⟨853054767534670,0,87014946768142⟩,
  ⟨853211627700734,0,88708730766209⟩,
  ⟨879529716220591,0,89464489910357⟩,
  ⟨887711741732019,0,90157805647511⟩,
  ⟨896196129484402,0,90695998346580⟩,
  ⟨890675267812441,0,92324469911915⟩,
  ⟨916277182639020,0,93021221559927⟩,
  ⟨899384038579956,0,96104039261857⟩,
  ⟨950257692044542,0,97182309319258⟩,
  ⟨957205128789907,0,98644105759525⟩,
  ⟨981766380466874,0,99111573472362⟩,
  ⟨980519154518058,0,100171231492917⟩,
  ⟨996624101070983,0,100680052878735⟩,
  ⟨1000835330953372,0,101276572662131⟩,
  ⟨1004810375659174,0,102072107758343⟩,
  ⟨1009310276312946,0,103213187885389⟩,
  ⟨1025977163749008,0,103828659395875⟩,
  ⟨1015606302779983,0,106096688513750⟩,
  ⟨1051985993822259,0,106994777645272⟩,
  ⟨1064475569283870,0,107541998362155⟩,
  ⟨1063387623813622,0,108745234342947⟩,
  ⟨1079138613747507,0,109576607311142⟩,
  ⟨1084136413894430,0,110739573232840⟩,
  ⟨1099696858012377,0,111509460664440⟩,
  ⟨1105118093305830,0,112507111998296⟩,
  ⟨1119737570431490,0,113040466953441⟩,
  ⟨1113916510152245,0,114689282891656⟩,
  ⟨1140185532995011,0,115360012483810⟩,
  ⟨1148476593344421,0,115872365633177⟩,
  ⟨1143385348123508,0,117406196454001⟩,
  ⟨1168032559725538,0,118009136935448⟩,
  ⟨1166594311721027,0,119358842698792⟩,
  ⟨1183123751731052,0,120405310224477⟩,
  ⟨1199724996153218,0,120838120833632⟩,
  ⟨1202833341881737,0,121392907479088⟩,
  ⟨1209259240262806,0,121859890931893⟩,
  ⟨1208312799415987,0,122888501922186⟩,
  ⟨1223749334631139,0,123402070381257⟩,
  ⟨1229445923041914,0,123859548458321⟩,
  ⟨1230120171017969,0,124707079814844⟩,
  ⟨1241955175515625,0,125218642078125⟩,
  ⟨1242321832187500,0,126205100937500⟩,
  ⟨1308173706250000,0,121592831250000⟩,
  ⟨1228502875000000,0,120335375000000⟩,
  ⟨1418882500000000,0,98782500000000⟩,
  ⟨1009150000000000,0,96650000000000⟩,
  ⟨1933000000000000,0,0⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real6 (x:ℝ) (lo:(-1/2:ℝ)≤x) (hi:x≤(-2/5:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-450000000000,0,50000000000⟩
  have hv : valid z 0 cell6=true := by decide
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 cell6 hv inBox)
  change (3237649079449:ℝ)/scale-1298154845958/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
private def cell7 : List Ball := [
  ⟨4960641016466,0,4698960995321⟩,
  ⟨10196794917671,0,6649005029466⟩,
  ⟨14016025411643,0,9614499867841⟩,
  ⟨24919872941786,0,11576313198709⟩,
  ⟨30400635291069,0,13740465351237⟩,
  ⟨32996823544653,0,17852751605764⟩,
  ⟨50015882276733,0,19623937876042⟩,
  ⟨54920588616334,0,21599550381936⟩,
  ⟨60397056918330,0,23800347495675⟩,
  ⟨63014715408350,0,27993511035012⟩,
  ⟨79926422958248,0,30020566108404⟩,
  ⟨85367885208761,0,32367472666629⟩,
  ⟨88160573956197,0,36838394688473⟩,
  ⟨104197130219015,0,39997421611675⟩,
  ⟨114014348904924,0,42986379576724⟩,
  ⟨124928255475380,0,45001821204120⟩,
  ⟨130358722623098,0,47325191698748⟩,
  ⟨133206386884509,0,51709785804613⟩,
  ⟨148968065577454,0,54790431722803⟩,
  ⟨160159672112730,0,56896243250642⟩,
  ⟨164201639436348,0,60139788408428⟩,
  ⟨173991802818260,0,63353569611940⟩,
  ⟨185040985908700,0,65863431075500⟩,
  ⟨189795070456499,0,69761042460499⟩,
  ⟨196024647717505,0,76390282292494⟩,
  ⟨224876761412473,0,78537325024996⟩,
  ⟨230616192937637,0,81035216093669⟩,
  ⟨231919035311814,0,86628522578264⟩,
  ⟨255404823440932,0,88868894725192⟩,
  ⟨257975882795338,0,93184295415308⟩,
  ⟨275120586023309,0,95400445526613⟩,
  ⟨279397069883453,0,98802578874805⟩,
  ⟨288014650582733,0,102999121895643⟩,
  ⟨304926747086337,0,105034431195937⟩,
  ⟨310366264568316,0,107402945705684⟩,
  ⟨313168677158420,0,111923025685000⟩,
  ⟨329156614207899,0,115229257108549⟩,
  ⟨339216928960506,0,118464678291117⟩,
  ⟨348915355197469,0,121704018129057⟩,
  ⟨360423224012657,0,124048433316313⟩,
  ⟨362883879936717,0,128679143322423⟩,
  ⟨380580600316417,0,131407558147847⟩,
  ⟨382096998417914,0,137470396160659⟩,
  ⟨404515007910432,0,141418486446429⟩,
  ⟨412424960447840,0,147333735892151⟩,
  ⟨432875197760800,0,151896740849976⟩,
  ⟨450624011196000,0,154429846526938⟩,
  ⟨451879944020002,0,160134644307343⟩,
  ⟨475600279899992,0,162536470818360⟩,
  ⟨476998600500042,0,167841876795876⟩,
  ⟨500006997499788,0,169601193239795⟩,
  ⟨504965012501062,0,171520476848955⟩,
  ⟨510174937494688,0,173713723375042⟩,
  ⟨514125312526562,0,177221652174322⟩,
  ⟨524373437367192,0,180867411752208⟩,
  ⟨533132813164039,0,185602122798499⟩,
  ⟨549335934179807,0,189337339906343⟩,
  ⟨558320329100966,0,194183185215372⟩,
  ⟨573398354495172,0,198758785790842⟩,
  ⟨588008227524141,0,202892850715033⟩,
  ⟨604958862379297,0,204752695597933⟩,
  ⟨610205688103515,0,206778894943075⟩,
  ⟨613971559482426,0,209961457616473⟩,
  ⟨625142202587868,0,212332542747246⟩,
  ⟨629288987060661,0,216186863337783⟩,
  ⟨638555064696694,0,221189625996109⟩,
  ⟨652224676516529,0,226861726732006⟩,
  ⟨673876617417354,0,230216008121337⟩,
  ⟨685616912913229,0,232731563846727⟩,
  ⟨686915435433856,0,238371191899889⟩,
  ⟨710422822830721,0,240716568334361⟩,
  ⟨712885885846393,0,245348477912705⟩,
  ⟨730570570768037,0,248085909397743⟩,
  ⟨732147146159816,0,254141200414448⟩,
  ⟨754264269200920,0,258220866435659⟩,
  ⟨763678653995400,0,263712839091447⟩,
  ⟨776606730023002,0,270978732717115⟩,
  ⟨801966349884989,0,276463656850292⟩,
  ⟨825168250575057,0,278575016838199⟩,
  ⟨829158747124715,0,281858168533139⟩,
  ⟨839206264376427,0,285042289144631⟩,
  ⟨848968678117866,0,288121383802643⟩,
  ⟨860156609410670,0,290225154801272⟩,
  ⟨864216952946649,0,293454410529853⟩,
  ⟨873915235266756,0,296678408691254⟩,
  ⟨885423823666220,0,298984109895025⟩,
  ⟨887880881668900,0,303519833903111⟩,
  ⟨905595591655500,0,306001788930026⟩,
  ⟨907022041722502,0,311493451463812⟩,
  ⟨929889791387491,0,313788732965784⟩,
  ⟨935551043062543,0,316696310883186⟩,
  ⟨937244784687287,0,323118384864319⟩,
  ⟨958776076563566,0,328407923879014⟩,
  ⟨971119617182171,0,335460001106449⟩,
  ⟨999401914089145,0,338949045721549⟩,
  ⟨1007990429554273,0,343377399526733⟩,
  ⟨1025047852228633,0,345919572702513⟩,
  ⟨1029760738856837,0,349918562327861⟩,
  ⟨1036196305715817,0,356698252961741⟩,
  ⟨1064018471420913,0,359736396693895⟩,
  ⟨1074907642895436,0,361887170287018⟩,
  ⟨1080461785522819,0,364487032956133⟩,
  ⟨1082691072385905,0,369872046197379⟩,
  ⟨1101544638070477,0,373907796458207⟩,
  ⟨1097276809647615,0,386131086321709⟩,
  ⟨1148615951761925,0,391019739923308⟩,
  ⟨1161920241190377,0,396589229213079⟩,
  ⟨1185398794048117,0,398773676008638⟩,
  ⟨1188006029759413,0,402931175141887⟩,
  ⟨1204969851202933,0,404843012253249⟩,
  ⟨1210150743985336,0,407032158640454⟩,
  ⟨1214246280073318,0,410457256564475⟩,
  ⟨1223768599633411,0,414258841594481⟩,
  ⟨1236157001832943,0,417568603069729⟩,
  ⟨1234214990835286,0,426814012256677⟩,
  ⟨1273925045823569,0,430072507729906⟩,
  ⟨1285374770882153,0,432493883883686⟩,
  ⟨1288126145589235,0,437171636914597⟩,
  ⟨1304369272053825,0,440744456259579⟩,
  ⟨1313153639730873,0,445284320783508⟩,
  ⟨1329231801345636,0,448594901285951⟩,
  ⟨1338840993271820,0,452066756578967⟩,
  ⟨1350795033640900,0,454769374626966⟩,
  ⟨1351024831795499,0,461411020669665⟩,
  ⟨1379875841022506,0,463589631162907⟩,
  ⟨1385620794887468,0,466163680463532⟩,
  ⟨1386896025562660,0,471961188377498⟩,
  ⟨1410519872186699,0,474643034850395⟩,
  ⟨1412400639066505,0,480407267592733⟩,
  ⟨1432996804667474,0,484519766648095⟩,
  ⟨1450015976662630,0,486291428288922⟩,
  ⟨1454920116686848,0,488268512378880⟩,
  ⟨1460399416565760,0,490471572664320⟩,
  ⟨1463002917171200,0,494677473075200⟩,
  ⟨1479985414144000,0,496700975616000⟩,
  ⟨1485072929280000,0,499215974400000⟩,
  ⟨1489635353600000,0,503222259200000⟩,
  ⟨1496823232000000,0,509644032000000⟩,
  ⟨1520883840000000,0,513668160000000⟩,
  ⟨1550580800000000,0,508880000000000⟩,
  ⟨1552096000000000,0,496152000000000⟩,
  ⟨1574520000000000,0,453120000000000⟩,
  ⟨1492400000000000,0,386600000000000⟩,
  ⟨1933000000000000,0,0⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real7 (x:ℝ) (lo:(-2/5:ℝ)≤x) (hi:x≤(0/1:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-200000000000,0,200000000000⟩
  have hv : valid z 0 cell7=true := by decide
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 cell7 hv inBox)
  change (4960641016466:ℝ)/scale-4698960995321/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
theorem real_head (x:ℝ) (lo:-4/5≤x) (hi:x≤0) : 1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  by_cases t0 : x≤(-31/40:ℝ)
  · exact real0 x (by linarith) t0
  by_cases t1 : x≤(-3/4:ℝ)
  · exact real1 x (by linarith) t1
  by_cases t2 : x≤(-7/10:ℝ)
  · exact real2 x (by linarith) t2
  by_cases t3 : x≤(-13/20:ℝ)
  · exact real3 x (by linarith) t3
  by_cases t4 : x≤(-3/5:ℝ)
  · exact real4 x (by linarith) t4
  by_cases t5 : x≤(-1/2:ℝ)
  · exact real5 x (by linarith) t5
  by_cases t6 : x≤(-2/5:ℝ)
  · exact real6 x (by linarith) t6
  exact real7 x (by linarith) (by linarith)
private def central : List Ball := [
  ⟨13832,4720,5⟩,
  ⟨82749435096,8795796086057,5⟩,
  ⟨11204989150515,16127093582860,5⟩,
  ⟨20356522799457,9604116895126,5⟩,
  ⟨12193799375437,13260445727983,5⟩,
  ⟨16955553687181,31013284068482,5⟩,
  ⟨39277383747950,32359329691095,5⟩,
  ⟨40917657158139,26912855331725,5⟩,
  ⟨34125469578055,32455420874017,5⟩,
  ⟨41241158524106,48463825093506,5⟩,
  ⟨61343206643154,46872673836648,5⟩,
  ⟨59319008742096,44250171008591,5⟩,
  ⟨56118579833625,54363916614908,5⟩,
  ⟨68935690467557,65805086624380,5⟩,
  ⟨83373273285561,72182356310346,5⟩,
  ⟨91357766895221,69044042470385,5⟩,
  ⟨87461811497677,74126795204816,5⟩,
  ⟨93965488834583,86501396781654,5⟩,
  ⟨109508745023103,85722220442222,5⟩,
  ⟨108558719014259,88818433876755,5⟩,
  ⟨112602328917840,105054087935890,5⟩,
  ⟨133026242185702,107320447547151,5⟩,
  ⟨135774436903161,96708652766849,5⟩,
  ⟨122549636678552,108459383169231,5⟩,
  ⟨137542189526268,132477248407955,5⟩,
  ⟨167686277160642,128433055648008,5⟩,
  ⟨162602874576466,128299811246578,5⟩,
  ⟨162566468098172,142228150555367,5⟩,
  ⟨180139374071266,149648498905593,5⟩,
  ⟨189539332566758,157636695906629,5⟩,
  ⟨199536647913959,153270072988073,5⟩,
  ⟨194144404019053,163377404136813,5⟩,
  ⟨206979364821321,177572758219137,5⟩,
  ⟨224806557334910,176355786444768,5⟩,
  ⟨223279423639170,176587312606977,5⟩,
  ⟨223659326915344,186042737546072,5⟩,
  ⟨235606905434321,192992850952775,5⟩,
  ⟨244411564697910,200515814861533,5⟩,
  ⟨253902260306171,204441964094154,5⟩,
  ⟨258865296253092,207548598834566,5⟩,
  ⟨262852100610848,216354117226936,5⟩,
  ⟨273940405633043,218779689621752,5⟩,
  ⟨277069945495067,227435853196444,5⟩,
  ⟨287980713892182,230940380267996,5⟩,
  ⟨292539032750187,247346125227303,5⟩,
  ⟨313241515958148,256502974364318,5⟩,
  ⟨324786465328487,260538197408616,5⟩,
  ⟨329933201169295,268601539804630,5⟩,
  ⟨340075218705042,269578382745333,5⟩,
  ⟨341466483201059,286979976311829,5⟩,
  ⟨363386803075294,292565337147676,5⟩,
  ⟨370429629849600,295112516708384,5⟩,
  ⟨373617941097387,293772049660798,5⟩,
  ⟨371966825498198,297320901639965,5⟩,
  ⟨376516554621025,306892899825491,5⟩,
  ⟨388632247479072,316141326420351,5⟩,
  ⟨400251919063148,315886624589934,5⟩,
  ⟨400007299515693,323906788054349,5⟩,
  ⟨410229722062775,339197861333558,5⟩,
  ⟨429535543900387,348789955314604,5⟩,
  ⟨441572979164810,347035743466872,5⟩,
  ⟨439439223321127,354548695423635,5⟩,
  ⟨448975717207040,364680290490726,5⟩,
  ⟨461664688858813,360116767226193,5⟩,
  ⟨455922284264615,359304992194162,5⟩,
  ⟨455041065638252,374069416550724,5⟩,
  ⟨473745462740560,390080677252459,5⟩,
  ⟨493855962174004,389006297827646,5⟩,
  ⟨492551938115977,393906320429379,5⟩,
  ⟨498866295273966,410565464557435,5⟩,
  ⟨519795498435918,409973527966714,5⟩,
  ⟨519088006025597,413839111577829,5⟩,
  ⟨524024566944675,422221663116268,5⟩,
  ⟨534712024985840,438537333860564,5⟩,
  ⟨555157943368790,432454471343855,5⟩,
  ⟨547556583340653,436992232863953,5⟩,
  ⟨553490187119718,461568528432873,5⟩,
  ⟨584513983148966,476439940780012,5⟩,
  ⟨603188439183144,474977697635746,5⟩,
  ⟨601414023922192,481686754585644,5⟩,
  ⟨609936141837083,491376326132113,5⟩,
  ⟨622152611610050,495631888300214,5⟩,
  ⟨627497346522361,495309578396432,5⟩,
  ⟨627171024692680,503676010637377,5⟩,
  ⟨637758586353566,511526399123877,5⟩,
  ⟨647639628485992,513208385477069,5⟩,
  ⟨649778164423971,515851062326241,5⟩,
  ⟨653144447378291,520671915261861,5⟩,
  ⟨659375043264166,539002810767678,5⟩,
  ⟨682405862919259,538496361405300,5⟩,
  ⟨681780944889579,539720164419162,5⟩,
  ⟨683397020599161,548030187160650,5⟩,
  ⟨693890739582414,553440537810951,5⟩,
  ⟨700848736470262,570347793598238,5⟩,
  ⟨722223949903227,584022671052627,5⟩,
  ⟨739508968474023,594698424734669,5⟩,
  ⟨752861028526542,587931373552279,5⟩,
  ⟨744412887377400,593851702366979,5⟩,
  ⟨752022827456641,611936416622906,5⟩,
  ⟨774798932333531,617238926931602,5⟩,
  ⟨781547157006521,626253373913580,5⟩,
  ⟨792936274013736,632745888858475,5⟩,
  ⟨801030687056200,625897485104200,5⟩,
  ⟨792400619264622,623346723879123,5⟩,
  ⟨789510283160087,656838683958074,5⟩,
  ⟨831699443474370,667613847255701,5⟩,
  ⟨845378511987464,682327289980390,5⟩,
  ⟨863917654387679,687582790458541,5⟩,
  ⟨870585967741629,694382461934616,5⟩,
  ⟨879122142216722,693462316659066,5⟩,
  ⟨878077815921310,705364891112290,5⟩,
  ⟨893117177632475,714075680617629,5⟩,
  ⟨903955795684807,702614366992244,5⟩,
  ⟨889567899394282,704209180702504,5⟩,
  ⟨891883790762527,737347835766387,5⟩,
  ⟨933567463758639,741585330559642,5⟩,
  ⟨938895794625801,741932715924257,5⟩,
  ⟨939411167147216,750311843841647,5⟩,
  ⟨950004731501556,757104457691907,5⟩,
  ⟨958627492181512,766330659530923,5⟩,
  ⟨970260528583240,770465237461603,5⟩,
  ⟨975531066734180,778416720267959,5⟩,
  ⟨985601992536014,786778576503106,5⟩,
  ⟨996131822861744,789103691429390,5⟩,
  ⟨998999879423797,783384282020560,5⟩,
  ⟨992133935687168,817544327768613,5⟩,
  ⟨1035209570942576,833307112553602,5⟩,
  ⟨1054577892847238,786533671187938,5⟩,
  ⟨995859837905544,792906495719988,5⟩,
  ⟨1004632616091390,874152133989786,5⟩,
  ⟨1106901203582062,892325349432316,4⟩,
  ⟨1128740449303803,786223472760276,4⟩,
  ⟨995231711882412,767575057609380,4⟩,
  ⟨973448370609180,943094136855948,4⟩,
  ⟨1194323954746453,975930208465836,4⟩,
  ⟨1233185605019060,720620288660738,4⟩,
  ⟨911989422074525,682346342195538,4⟩,
  ⟨867764488964979,1093934636231196,3⟩,
  ⟨1385607245258007,1159718114961825,3⟩,
  ⟨1462500010430556,545945406355552,3⟩,
  ⟨690714303523795,494278283525239,2⟩,
  ⟨634986852911907,1472209699967042,1⟩,
  ⟨1864528746274000,1538212386101000,0⟩,
  ⟨1933000000000000,0,0⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem center_head : ‖PrimeAnalytic.head c‖ ≤ 1/10^7 := by
  let z : Ball := ⟨-7486422000,795764297000,0⟩
  have hv : valid z 0 central=true := by decide
  have eq : center z=c := by apply Complex.ext <;> norm_num [center_re,center_im,c,z,scale]
  have hc : covers z c := by rw [covers_iff,eq]; norm_num [z]
  have hx := distance_bound (verify z 0 central hv hc) 0
  change ‖horner c 0 144-0‖ ≤ (5:ℝ)/scale+(|(13832:ℝ)/scale-(0:ℂ).re|+|(4720:ℝ)/scale-(0:ℂ).im|) at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
private def disk : List (Ball×Ball) := [
  (⟨13832,4720,259537816⟩,⟨-27974841585951,28541647587265,3027710423⟩),
  (⟨82749435096,8795796086057,312055690⟩,⟨25143176191401,35022127404716,3305924364⟩),
  (⟨11204989150515,16127093582860,354463737⟩,⟨23577641120307,-17737286361412,3622956079⟩),
  (⟨20356522799457,9604116895126,403986806⟩,⟨-34393707704393,-3724259208415,3959968252⟩),
  (⟨12193799375437,13260445727983,471250233⟩,⟨-20791273124838,58739955412148,4244232174⟩),
  (⟨16955553687181,31013284068482,526959836⟩,⟨35285953735016,47102717994504,4525211187⟩),
  (⟨39277383747950,32359329691095,566849857⟩,⟨18572875135313,4841113940951,4898772386⟩),
  (⟨40917657158139,26912855331725,621249021⟩,⟨-27469931280204,28338081522022,5255781284⟩),
  (⟨34125469578055,32455420874017,690528406⟩,⟨-4445470451251,77445899191989,5581514986⟩),
  (⟨41241158524106,48463825093506,747988964⟩,⟨36957279557464,57064574718684,5900397166⟩),
  (⟨61343206643154,46872673836648,796478946⟩,⟨13094829087913,30521466922661,6299771048⟩),
  (⟨59319008742096,44250171008591,862630915⟩,⟨-16704265345354,58244928816853,6675604684⟩),
  (⟨56118579833625,54363916614908,936379469⟩,⟨5737520126302,91459106617949,7023985699⟩),
  (⟨68935690467557,65805086624380,997991877⟩,⟨32982448804102,79107909274440,7362453541⟩),
  (⟨83373273285561,72182356310346,1048782376⟩,⟨9297937677907,63236333152896,7769839448⟩),
  (⟨91357766895221,69044042470385,1105980286⟩,⟨-6327574706639,103180301530674,8159772496⟩),
  (⟨87461811497677,74126795204816,1175710746⟩,⟨37615676559897,117506879522358,8501617900⟩),
  (⟨93965488834583,86501396781654,1239018649⟩,⟨39625831298016,70439396176489,8904473970⟩),
  (⟨109508745023103,85722220442222,1299452784⟩,⟨-18377404985193,87991500747200,9335370347⟩),
  (⟨108558719014259,88818433876755,1372017768⟩,⟨461479517619,159510384730215,9714738891⟩),
  (⟨112602328917840,105054087935890,1437110339⟩,⟨69752296349497,140265974101977,10043688784⟩),
  (⟨133026242185702,107320447547151,1489898646⟩,⟨42145431001112,79116928959630,10497989083⟩),
  (⟨135774436903161,96708652766849,1565406616⟩,⟨-20997924130041,117856764341880,10947661324⟩),
  (⟨122549636678552,108459383169231,1661244618⟩,⟨13505132491404,180262492585284,11319800337⟩),
  (⟨137542189526268,132477248407955,1731991536⟩,⟨61510465746378,155292923038579,11666337201⟩),
  (⟨167686277160642,128433055648008,1787574391⟩,⟨35005700676764,133096878517776,12089186988⟩),
  (⟨162602874576466,128299811246578,1863266108⟩,⟨7536088419475,160274538632090,12521741335⟩),
  (⟨162566468098172,142228150555367,1940203116⟩,⟨24508717910622,194588897312315,12900614288⟩),
  (⟨180139374071266,149648498905593,2004869960⟩,⟨58309275596942,195025246674281,13249159078⟩),
  (⟨189539332566758,157636695906629,2063729079⟩,⟨48531611640339,164454134645269,13660032082⟩),
  (⟨199536647913959,153270072988073,2129995264⟩,⟨15838329503280,189612004991955,14098427946⟩),
  (⟨194144404019053,163377404136813,2206622673⟩,⟨35072703698620,223738996743660,14482376193⟩),
  (⟨206979364821321,177572758219137,2268368067⟩,⟨60041999861801,215462244310782,14862718123⟩),
  (⟨224806557334910,176355786444768,2324558638⟩,⟨51086657546253,206571345077760,15288484533⟩),
  (⟨223279423639170,176587312606977,2396125468⟩,⟨39711755586030,216013042781988,15731848394⟩),
  (⟨223659326915344,186042737546072,2472977468⟩,⟨39833464366919,230783615070056,16169593589⟩),
  (⟨235606905434321,192992850952775,2545127091⟩,⟨49799999470974,245550872277652,16593945970⟩),
  (⟨244411564697910,200515814861533,2614622118⟩,⟨58889025500650,244005288830983,17026330866⟩),
  (⟨253902260306171,204441964094154,2684436075⟩,⟨52018310207586,244574686898249,17485554603⟩),
  (⟨258865296253092,207548598834566,2761303993⟩,⟨48970055881675,259474289460127,17946810349⟩),
  (⟨262852100610848,216354117226936,2841074249⟩,⟨56710694293658,268242097998747,18401184781⟩),
  (⟨273940405633043,218779689621752,2923559449⟩,⟨64719556216899,272373608927937,18849050438⟩),
  (⟨277069945495067,227435853196444,3011576063⟩,⟨58976458613321,266296021849449,19311756859⟩),
  (⟨287980713892182,230940380267996,3103205270⟩,⟨47132997985252,287335582442973,19762277044⟩),
  (⟨292539032750187,247346125227303,3191179116⟩,⟨53149474469852,307890334227919,20180545817⟩),
  (⟨313241515958148,256502974364318,3263528185⟩,⟨67645029666158,326209184338428,20570343053⟩),
  (⟨324786465328487,260538197408616,3334202042⟩,⟨85558131143938,322332771593363,20950157602⟩),
  (⟨329933201169295,268601539804630,3405740984⟩,⟨70404408112848,306432437136048,21372602592⟩),
  (⟨340075218705042,269578382745333,3480960346⟩,⟨49496550527262,338417116151923,21791087606⟩),
  (⟨341466483201059,286979976311829,3551207944⟩,⟨68084419927167,366264514597338,22166813099⟩),
  (⟨363386803075294,292565337147676,3604419056⟩,⟨96097005932464,370188712310098,22528564703⟩),
  (⟨370429629849600,295112516708384,3658724705⟩,⟨97579396687712,343823044595611,22942294575⟩),
  (⟨373617941097387,293772049660798,3724031512⟩,⟨66154339749451,346262437437777,23412145707⟩),
  (⟨371966825498198,297320901639965,3802971985⟩,⟨65112225506658,383687769484392,23853511014⟩),
  (⟨376516554621025,306892899825491,3883667418⟩,⟨100177220834096,390384893285073,24250531957⟩),
  (⟨388632247479072,316141326420351,3957531329⟩,⟨96700109282853,361578283801087,24693034282⟩),
  (⟨400251919063148,315886624589934,4035338746⟩,⟨61001893868935,380885552421301,25167463213⟩),
  (⟨400007299515693,323906788054349,4122524209⟩,⟨75603728208177,425301066545108,25576084959⟩),
  (⟨410229722062775,339197861333558,4199302093⟩,⟨112148049561140,419453860254183,25950994517⟩),
  (⟨429535543900387,348789955314604,4258909769⟩,⟨92544133393963,397975469742689,26394671362⟩),
  (⟨441572979164810,347035743466872,4320315741⟩,⟨68133911956651,437967332622650,26851177364⟩),
  (⟨439439223321127,354548695423635,4390065702⟩,⟨109208375236552,465574709468928,27247160583⟩),
  (⟨448975717207040,364680290490726,4452414616⟩,⟨130794612995030,425739329572209,27685234276⟩),
  (⟨461664688858813,360116767226193,4519919564⟩,⟨86368855449133,414976499208576,28215276507⟩),
  (⟨455922284264615,359304992194162,4612118715⟩,⟨74322222830549,463701403396079,28714702527⟩),
  (⟨455041065638252,374069416550724,4709617350⟩,⟨117126992517096,477329759761928,29144822065⟩),
  (⟨473745462740560,390080677252459,4787778374⟩,⟨113847873552734,447074791291178,29624737130⟩),
  (⟨493855962174004,389006297827646,4861385318⟩,⟨77457725859411,476809790070698,30138851524⟩),
  (⟨492551938115977,393906320429379,4948544726⟩,⟨109078689202710,520603405706687,30576498153⟩),
  (⟨498866295273966,410565464557435,5028452314⟩,⟨142875142279819,488483818548144,31019774110⟩),
  (⟨519795498435918,409973527966714,5102613775⟩,⟨103107207479210,472688274037592,31548472605⟩),
  (⟨519088006025597,413839111577829,5191008694⟩,⟨78863915364106,522001793196056,32065413111⟩),
  (⟨524024566944675,422221663116268,5284473550⟩,⟨130640352748520,558183653682649,32483112002⟩),
  (⟨534712024985840,438537333860564,5367214396⟩,⟨155117333424837,506318767930081,32934210880⟩),
  (⟨555157943368790,432454471343855,5452340626⟩,⟨97542632040211,501794772827700,33467133916⟩),
  (⟨547556583340653,436992232863953,5562131650⟩,⟨86746903738508,564695512309297,33929040181⟩),
  (⟨553490187119718,461568528432873,5660831874⟩,⟨135100951898281,585263579176006,34295405939⟩),
  (⟨584513983148966,476439940780012,5726570937⟩,⟨142054172348604,563420042165605,34688205612⟩),
  (⟨603188439183144,474977697635746,5786983942⟩,⟨116582775260558,578389204838890,35115081639⟩),
  (⟨601414023922192,481686754585644,5856051162⟩,⟨127242077754731,608067819322391,35510313771⟩),
  (⟨609936141837083,491376326132113,5919363235⟩,⟨152333891350989,605146059080854,35895933869⟩),
  (⟨622152611610050,495631888300214,5977676263⟩,⟨143163078231276,589052490552492,36334864085⟩),
  (⟨627497346522361,495309578396432,6044019854⟩,⟨123517417968243,607478328191223,36800230593⟩),
  (⟨627171024692680,503676010637377,6116604174⟩,⟨136385866972767,631634978428095,37243126738⟩),
  (⟨637758586353566,511526399123877,6184013143⟩,⟨156848411464255,628576185018951,37688919029⟩),
  (⟨647639628485992,513208385477069,6253537974⟩,⟨150766333543866,615336122104803,38181404251⟩),
  (⟨649778164423971,515851062326241,6334139879⟩,⟨130906177912795,625853426532710,38705805454⟩),
  (⟨653144447378291,520671915261861,6424291904⟩,⟨138338577966776,654971089375171,39200916895⟩),
  (⟨659375043264166,539002810767678,6505948167⟩,⟨151878400466757,653333457480828,39700826173⟩),
  (⟨682405862919259,538496361405300,6579563812⟩,⟨150569218136950,665272668981427,40218302319⟩),
  (⟨681780944889579,539720164419162,6670465279⟩,⟨164041671093425,666005805456787,40731676993⟩),
  (⟨683397020599161,548030187160650,6771274735⟩,⟨154380834643810,651197334917478,41275758649⟩),
  (⟨693890739582414,553440537810951,6876976826⟩,⟨129213284547186,676761400068792,41821021160⟩),
  (⟨700848736470262,570347793598238,6978858760⟩,⟨140470698940419,717026173633640,42308861248⟩),
  (⟨722223949903227,584022671052627,7062060377⟩,⟨174001634182885,729425287725148,42755431624⟩),
  (⟨739508968474023,594698424734669,7130831902⟩,⟨175975060817313,708991233775325,43248750802⟩),
  (⟨752861028526542,587931373552279,7208250367⟩,⟨158936404493551,723450530369833,43769733282⟩),
  (⟨744412887377400,593851702366979,7307778667⟩,⟨169767530172670,734143933968275,44267621605⟩),
  (⟨752022827456641,611936416622906,7399697107⟩,⟨160441956922531,730183753252684,44789569615⟩),
  (⟨774798932333531,617238926931602,7479173844⟩,⟨149182478911990,770630367221487,45304083469⟩),
  (⟨781547157006521,626253373913580,7558494017⟩,⟨188891201630225,792886236823767,45768731199⟩),
  (⟨792936274013736,632745888858475,7634981299⟩,⟨208363747667657,757115110228386,46272258324⟩),
  (⟨801030687056200,625897485104200,7728652151⟩,⟨171886618113317,743159910363752,46845289905⟩),
  (⟨792400619264622,623346723879123,7859186178⟩,⟨157885648330602,778285737240306,47369873528⟩),
  (⟨789510283160087,656838683958074,7983595999⟩,⟨160070013731792,792227403935845,47847989865⟩),
  (⟨831699443474370,667613847255701,8072541338⟩,⟨164521769760151,842457688631345,48264408467⟩),
  (⟨845378511987464,682327289980390,8147925961⟩,⟨209259263339809,853632340173390,48619367973⟩),
  (⟨863917654387679,687582790458541,8212152379⟩,⟨216387227233286,820643031374140,49013508970⟩),
  (⟨870585967741629,694382461934616,8275343570⟩,⟨166385256735069,820535820372255,49487904454⟩),
  (⟨879122142216722,693462316659066,8344531298⟩,⟨168098742764667,894081865745791,49898670116⟩),
  (⟨878077815921310,705364891112290,8417147988⟩,⟨245523770469039,889887849039652,50228477019⟩),
  (⟨893117177632475,714075680617629,8477983885⟩,⟨228570852976115,811650172967180,50681836271⟩),
  (⟨903955795684807,702614366992244,8554496130⟩,⟨144992062274540,847360799530636,51210581074⟩),
  (⟨889567899394282,704209180702504,8665675883⟩,⟨188677953815810,933898790303959,51568303517⟩),
  (⟨891883790762527,737347835766387,8759949202⟩,⟨255287428823895,881284383035403,51878858789⟩),
  (⟨933567463758639,741585330559642,8820144718⟩,⟨183555952463394,850636124498045,52317998206⟩),
  (⟨938895794625801,741932715924257,8888018584⟩,⟨145519565493966,947831442211415,52706552146⟩),
  (⟨939411167147216,750311843841647,8961444342⟩,⟨257576598669979,995223431767361,52900363320⟩),
  (⟨950004731501556,757104457691907,9031210242⟩,⟨307391996740501,867250351927456,53152093819⟩),
  (⟨958627492181512,766330659530923,9095843702⟩,⟨134508343250479,817111940900406,53662667396⟩),
  (⟨970260528583240,770465237461603,9156678736⟩,⟨68493272677733,1049606546735200,54015307796⟩),
  (⟨975531066734180,778416720267959,9215954069⟩,⟨351483896969304,1136525527329018,53920014458⟩),
  (⟨985601992536014,786778576503106,9266800585⟩,⟨446967968259751,792661730507161,54047296938⟩),
  (⟨996131822861744,789103691429390,9314097801⟩,⟨10962683118924,690005552397775,54817474844⟩),
  (⟨998999879423797,783384282020560,9376529748⟩,⟨-105654393145107,1242614393993239,54892725735⟩),
  (⟨992133935687168,817544327768613,9420274249⟩,⟨547095855706367,1374392571399827,54218325374⟩),
  (⟨1035209570942576,833307112553602,9401483229⟩,⟨685666928851395,606939171656986,54185051851⟩),
  (⟨1054577892847238,786533671187938,9412207263⟩,⟨-221307061062791,465675280285336,54884242639⟩),
  (⟨995859837905544,792906495719988,9490724698⟩,⟨-396791311910631,1533290009083219,54109360231⟩),
  (⟨1004632616091390,874152133989786,9476406670⟩,⟨844801340528737,1753156548892840,52331037303⟩),
  (⟨1106901203582062,892325349432316,9308638798⟩,⟨1084769189153597,319163380523873,51812482875⟩),
  (⟨1128740449303803,786223472760276,9204679803⟩,⟨-586360963243707,60773027827077,52238505175⟩),
  (⟨995231711882412,767575057609380,9264683607⟩,⟨-869430092600526,1995693450542964,49932912778⟩),
  (⟨973448370609180,943094136855948,9147992995⟩,⟨1344420869002916,2303211601913253,46233685447⟩),
  (⟨1194323954746453,975930208465836,8686864486⟩,⟨1666010867817920,-204293375918490,44415114057⟩),
  (⟨1233185605019060,720620288660738,8382252328⟩,⟨-1167309721495621,-532929526013959,42742046694⟩),
  (⟨911989422074525,682346342195538,8450547197⟩,⟨-1502465418390446,2627093527083213,37549798945⟩),
  (⟨867764488964979,1093934636231196,8078224941⟩,⟨1954498310057624,2960170137173227,30571868039⟩),
  (⟨1385607245258007,1159718114961825,6888126659⟩,⟨2255619067218813,-736119455492565,25760297011⟩),
  (⟨1462500010430556,545945406355552,6074909180⟩,⟨-1620344466515465,-981431910517791,21268067094⟩),
  (⟨690714303523795,494278283525239,6087651574⟩,⟨-1826972454326279,2921387985838126,12987280117⟩),
  (⟨634986852911907,1472209699967042,4955426706⟩,⟨1850057492548000,3076424772202000,3866000000⟩),
  (⟨1864528746274000,1538212386101000,1933000000⟩,⟨1933000000000000,0,0⟩),
  (⟨1933000000000000,0,0⟩,⟨0,0,0⟩)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem quotient_bound (z w:ℂ) (hz:‖z-c‖≤δ) (hw:‖w-c‖≤δ) : ‖quotient z w 0 144-D‖ ≤ 1 := by
  let b : Ball := ⟨-7486422000,795764297000,1000000⟩
  have hv : validQ b b 0 disk=true := by decide
  have eq : center b=c := by apply Complex.ext <;> norm_num [center_re,center_im,c,b,scale]
  have cov (u:ℂ) (hu:‖u-c‖≤δ) : covers b u := by rw [covers_iff,eq]; convert hu using 1; norm_num [b,scale,δ]
  have hc : covers (⟨-27974841585951,28541647587265,3027710423⟩ : Ball) (quotient z w 0 144) := (verifyQ b b 0 disk hv (cov z hz) (cov w hw)).2
  exact (distance_bound hc D).trans (by norm_num [scale,D])
end PrimeCertificates

namespace PrimeAnalytic
open PrimeCertificates CertifiedHorner
open scoped Topology NNReal

private theorem triangle (a b d:ℂ) : ‖a-d‖≤‖a-b‖+‖b-d‖ := by
  simpa [dist_eq_norm] using dist_triangle a b d

private theorem c_norm : ‖c‖+δ<R := by
  have h : ‖c‖^2=633296862894266293/1000000000000000000 := (Complex.sq_norm c).trans (by norm_num [c,Complex.normSq_apply])
  by_contra! hn
  have b : (799/1000:ℝ) ≤ ‖c‖ := by dsimp [δ,R] at hn; linarith
  nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤799/1000) b 2]

private theorem D_norm : 40≤‖D‖ := by
  have h : ‖D‖^2=1625 := (Complex.sq_norm D).trans (by norm_num [D,Complex.normSq_apply])
  by_contra! hn
  nlinarith [pow_le_pow_left₀ (norm_nonneg D) hn.le 2]

private theorem disk_norm {z:ℂ} (hz:‖z-c‖≤δ) : ‖z‖<R := by
  have h := triangle z c 0
  simp only [sub_zero] at h
  linarith [c_norm]

private theorem cval : ‖value c‖≤1/10^6 := by
  have hc : ‖c-c‖≤δ := by norm_num [δ]
  rw [split (disk_norm hc).le]
  exact (norm_add_le _ _).trans (by linarith [center_head,rest_bound (disk_norm hc).le])

private theorem error {z w:ℂ} (hz:‖z-c‖≤δ) (hw:‖w-c‖≤δ) :
    ‖(value z-value w)-(z-w)*D‖ ≤ 2*‖z-w‖ := by
  have headDiff : head z-head w=(z-w)*quotient z w 0 144 := by rw [head_eq,head_eq,diff]
  have eq : (value z-value w)-(z-w)*D=
      (z-w)*(quotient z w 0 144-D)+(rest z-rest w) := by
    rw [split (disk_norm hz).le,split (disk_norm hw).le]
    linear_combination headDiff
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have h := mul_le_mul_of_nonneg_left (quotient_bound z w hz hw) (norm_nonneg (z-w))
  linarith [rest_lipschitz (disk_norm hz).le (disk_norm hw).le, norm_nonneg (z-w)]

theorem nonreal_zero : ∃z:ℂ, z≠0 ∧ ‖z‖<R ∧ value z=0 := by
  let f (z:ℂ) := z-value z/D
  have Dn : D≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<40) D_norm)
  have small {z w:ℂ} (hz:‖z-c‖≤δ) (hw:‖w-c‖≤δ) : ‖f z-f w‖ ≤ (1/2:ℝ)*‖z-w‖ := by
    have eq : f z-f w= -((value z-value w)-(z-w)*D)/D := by dsimp [f]; field_simp;ring
    rw [eq,norm_div,norm_neg,div_le_iff₀ (norm_pos_iff.mpr Dn)]
    apply (error hz hw).trans
    nlinarith [mul_le_mul_of_nonneg_left D_norm (norm_nonneg (z-w)),norm_nonneg (z-w)]
  have centerMove : ‖f c-c‖ ≤ δ/2 := by
    have e : f c-c= -(value c/D) := by dsimp [f];ring
    rw [e,norm_neg,norm_div,div_le_iff₀ (norm_pos_iff.mpr Dn)]
    dsimp [δ]; linarith [D_norm,cval]
  let s := Metric.closedBall c δ
  have hc : c∈s := Metric.mem_closedBall_self (by norm_num [δ])
  have maps : Set.MapsTo f s s := by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm] at hz ⊢
    have h := small hz (show ‖c-c‖≤δ by norm_num [δ])
    linarith [triangle (f z) (f c) c]
  let k : ℝ≥0 := 1/2
  have co : ContractingWith k (maps.restrict f s s) := by
    refine ⟨by norm_num [k], LipschitzWith.of_dist_le_mul (fun z w => ?_)⟩
    have zmem := z.property
    have wmem := w.property
    rw [Metric.mem_closedBall,dist_eq_norm] at zmem wmem
    simpa only [Subtype.dist_eq,dist_eq_norm,Set.MapsTo.val_restrict_apply,k,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using small zmem wmem
  obtain ⟨z,hz,he,_,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps co hc (by simp)
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have ze : value z=0 := by
    change z-value z/D=z at he
    exact (div_eq_zero_iff.mp (by linear_combination -he : value z/D=0)).resolve_right Dn
  refine ⟨z,?_,disk_norm hz,ze⟩
  rintro rfl
  have h:= Complex.abs_im_le_norm (0-c)
  norm_num [c,δ] at hz h
  linarith

theorem real_nonzero (x:ℝ) (hx:|x|≤R) : (∑'n,(PrimeIndex.p n:ℝ)*x^n)≠0 := by
  obtain ⟨lo,hi⟩:=abs_le.mp hx
  by_cases h:0≤x
  · apply ne_of_gt
    have s:=global h hi
    have low: (PrimeIndex.p 0:ℝ)*x^0 ≤ ∑'n,(PrimeIndex.p n:ℝ)*x^n :=
      s.le_tsum 0 (fun _ _ => by positivity)
    have p0 : PrimeIndex.p 0=7 := (PrimeIndex.first 0 (by decide)).trans (by decide)
    rw [p0] at low; norm_num at low; linarith
  · have xn : ‖(x:ℂ)‖≤R := by simpa [Real.norm_eq_abs] using hx
    have rr := rest_bound xn
    have rr' := (Complex.abs_re_le_norm (rest (x:ℂ))).trans rr
    have hh:=real_head x (by dsimp [R] at lo;linarith) (le_of_not_ge h)
    have pos : 0 < (value x).re := by
      rw [split xn,Complex.add_re]
      linarith [(abs_le.mp rr').1]
    intro e
    have eq : value (x:ℂ)=0 := by
      have h0:= congrArg Complex.ofReal e
      simpa [value,Complex.ofReal_tsum] using h0
    rw [eq] at pos; norm_num at pos
end PrimeAnalytic

namespace OMA.S_oeis_a225131
open Filter Finset
open scoped Topology

private structure PrimeStream where
  term : ℕ → ℕ
  increasing : StrictMono term
  prime (n : ℕ) : (term n).Prime

section
variable (s : PrimeStream)

private noncomputable def scaleInput : ℕ → ℤ
  | 0 => 1
  | n+1 => (s.term (n+1) : ℤ) * (s.term 0:ℤ)^n
private noncomputable def intSeries : PowerSeries ℤ :=
  (PowerSeries.mk (scaleInput s)).invOfUnit 1
private noncomputable def c (n : ℕ) : ℤ := PowerSeries.coeff n (intSeries s)
private theorem c_zero : c s 0 = 1 := by
  simp [c, intSeries, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
private theorem c_rec (n : ℕ) :
    (∑ i ∈ range (n+1), (s.term (i+1) : ℤ)*(s.term 0:ℤ)^i*c s (n-i)) + c s (n+1) = 0 := by
  have h := congrArg (PowerSeries.coeff (n+1))
    (PowerSeries.mul_invOfUnit (PowerSeries.mk (scaleInput s)) 1 (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; rfl))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at h
  simpa [scaleInput, c, intSeries] using h
private theorem b_rec (n : ℕ) :
    (∑ i ∈ range (n+1), (s.term (i+1) : ℚ)*reciprocal s.term (n-i)) + (s.term 0:ℚ)*reciprocal s.term (n+1) = 0 := by
  have h := congrArg (PowerSeries.coeff (n+1))
    (PowerSeries.mul_inv_cancel (primeSeries s.term) (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [primeSeries, (s.prime 0).ne_zero]))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at h
  simpa [reciprocal, primeSeries, (s.prime 0).ne_zero] using h
private theorem b_zero : reciprocal s.term 0 = 1/(s.term 0:ℚ) := by
  rw [reciprocal, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff, primeSeries, PowerSeries.coeff_mk]
  exact inv_eq_one_div _
private theorem c_scale (n : ℕ) : (c s n : ℚ) = (s.term 0:ℚ)^(n+1)*reciprocal s.term n := by
  have hd : (s.term 0:ℚ) ≠ 0 := by exact_mod_cast (s.prime 0).ne_zero
  induction n using Nat.strong_induction_on with
  | h n IH =>
    cases n with
    | zero => simp [c_zero s, b_zero s, hd]
    | succ n =>
      have hc : (∑ i ∈ range (n+1), (s.term (i+1):ℚ)*(s.term 0:ℚ)^i*(c s (n-i):ℚ)) + (c s (n+1):ℚ) = 0 := by
        exact_mod_cast c_rec s n
      have hs : (∑ i ∈ range (n+1), (s.term (i+1):ℚ)*(s.term 0:ℚ)^i*(c s (n-i):ℚ)) =
          (s.term 0:ℚ)^(n+1)*(∑ i ∈ range (n+1), (s.term (i+1):ℚ)*reciprocal s.term (n-i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [IH (n-i) (by omega)]
        have hpow : (s.term 0:ℚ)^i * (s.term 0:ℚ)^(n-i+1) = (s.term 0:ℚ)^(n+1) := by rw [← pow_add]; congr 1; omega
        linear_combination (s.term (i+1) : ℚ) * reciprocal s.term (n-i) * hpow
      rw [hs] at hc
      rw [pow_succ (s.term 0:ℚ) (n+1)]
      linear_combination hc - (s.term 0:ℚ)^(n+1)*b_rec s n
private theorem c_mod (n : ℕ) : (c s n : ZMod (s.term 0)) ≠ 0 := by
  let : Fact (Nat.Prime (s.term 0)) := ⟨s.prime 0⟩
  induction n with
  | zero => simp [c_zero s]
  | succ n ih =>
    have h := congrArg (Int.castRingHom (ZMod (s.term 0))) (c_rec s n)
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, Int.coe_castRingHom,
      Int.cast_natCast] at h
    rw [Finset.sum_range_succ'] at h
    simp at h
    intro hn
    rw [hn, add_zero, mul_eq_zero] at h
    apply h.elim _ ih
    intro he
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).1 he
    exact ((Nat.dvd_prime (s.prime 1)).1 hdiv).elim (s.prime 0).ne_one (s.increasing (by decide : 0<1)).ne
private theorem num_eq (n : ℕ) : numerator s.term n = c s n := by
  have co : (c s n).natAbs.Coprime (s.term 0) := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd (s.prime 0)]
    exact fun h => c_mod s n <| (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      (Int.dvd_natAbs.1 <| Int.natCast_dvd_natCast.2 h)
  have hn : 0 < (s.term 0:ℤ) := by exact_mod_cast (s.prime 0).pos
  have h := Rat.num_div_eq_of_coprime (a := c s n) (b := (s.term 0:ℤ)^(n+1)) (by positivity)
      (by simpa using co.pow_right (n+1))
  have he : reciprocal s.term n = (c s n : ℚ)/(s.term 0:ℚ)^(n+1) := by
    rw [c_scale s]; field_simp [ne_of_gt hn, (s.prime 0).ne_zero]
  simpa [numerator, he] using h
private theorem c_ne (n : ℕ) : c s n ≠ 0 := fun h => c_mod s n (by simp [h])
private theorem br_scale (n : ℕ) : (c s n : ℝ) = (s.term 0:ℝ)^(n+1)*(reciprocal s.term n : ℝ) := by
  exact_mod_cast c_scale s n
private theorem r_ne (n : ℕ) : (reciprocal s.term n : ℝ) ≠ 0 := by
  intro h
  have h' := br_scale s n
  rw [h, mul_zero, Int.cast_eq_zero] at h'
  exact c_ne s n h'

end
private noncomputable def stream : PrimeStream where
  term := PrimeIndex.p
  increasing := Nat.nth_strictMono (Nat.infinite_setOfPred_prime_and_modEq (by decide : 6 ≠ 0) (by decide : Nat.Coprime 1 6))
  prime n := (Nat.nth_mem_of_infinite (Nat.infinite_setOfPred_prime_and_modEq (by decide : 6 ≠ 0) (by decide : Nat.Coprime 1 6)) n).1

private theorem convolution (n:ℕ) :
    ∑ k∈range (n+1), (stream.term k:ℝ)*(reciprocal stream.term (n-k):ℝ)=if n=0 then 1 else 0 := by
  cases n with
  | zero => simp [b_zero,div_eq_mul_inv,(stream.prime 0).ne_zero]
  | succ n =>
    rw [sum_range_succ']
    simpa [Nat.add_sub_add_right] using (show
      (∑ i∈range (n+1),(stream.term (i+1):ℝ)*(reciprocal stream.term (n-i):ℝ))+
        (stream.term 0:ℝ)*(reciprocal stream.term (n+1):ℝ)=0 by exact_mod_cast b_rec stream n)

theorem result : ¬∃L:ℝ, Tendsto (fun n =>
    (numerator (primesIn 6 1) (n+1):ℝ)/numerator (primesIn 6 1) n) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  let a (n:ℕ) : ℝ := stream.term n
  let b (n:ℕ) : ℝ := reciprocal stream.term n
  let l : ℝ := L/(stream.term 0:ℝ)
  change Tendsto (fun n => (numerator stream.term (n+1):ℝ)/numerator stream.term n) _ _ at hL
  have hd : (stream.term 0:ℝ) ≠ 0 := by exact_mod_cast (stream.prime 0).ne_zero
  have bn (n:ℕ) : b n≠0 := r_ne stream n
  have ratio : Tendsto (fun n => b (n+1)/b n) atTop (𝓝 l) := by
    have h := hL.div_const (stream.term 0:ℝ)
    apply h.congr'
    apply Eventually.of_forall
    intro n
    dsimp [b]
    rw [num_eq stream,num_eq stream,br_scale stream,br_scale stream,pow_succ (stream.term 0:ℝ) (n+1)]
    field_simp [hd]
  obtain ⟨z,hz,hzr,hval⟩:=PrimeAnalytic.nonreal_zero
  have ob := ReciprocalLimit.complex_obstruction a b bn l ratio convolution z hz (by
    simpa only [a,stream,Complex.ofReal_natCast] using PrimeAnalytic.sumNorm hzr.le) (by
    simpa only [a,stream,PrimeAnalytic.value,Complex.ofReal_natCast] using hval)
  have labs : 0 < |l| := by
    by_contra! h
    have e : |l|=0:=le_antisymm h (abs_nonneg _)
    rw [e,zero_mul] at ob; linarith
  have q : |l⁻¹| < PrimeAnalytic.R := by
    rw [abs_inv,inv_lt_iff_one_lt_mul₀ labs]
    have p := mul_lt_mul_of_pos_left hzr labs
    linarith
  have inv : Tendsto (fun n => b n/b (n+1)) atTop (𝓝 l⁻¹) := by
    simpa [inv_div] using ratio.inv₀ (abs_pos.mp labs)
  have realZ := ReciprocalLimit.real_zero a b bn l⁻¹ PrimeAnalytic.R q inv (by
    simpa [a,stream] using PrimeAnalytic.global (show 0≤PrimeAnalytic.R by norm_num [PrimeAnalytic.R]) le_rfl) (by
    intro n hn
    simpa [hn.ne'] using convolution n)
  exact PrimeAnalytic.real_nonzero l⁻¹ q.le realZ
end OMA.S_oeis_a225131

theorem OMA.solution : type_of% @OMA.S_oeis_a225131.main := OMA.S_oeis_a225131.result
