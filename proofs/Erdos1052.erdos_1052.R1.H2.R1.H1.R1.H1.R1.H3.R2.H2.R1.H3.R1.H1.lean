import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1
import Mathlib

/-!
# The total prime-factor multiplicity of the odd part of the binary exponent

Write `a=4m` with `m` odd and coprime to five. The occurrence rules replace
each prime `p ≥ 5` by the prime factors of `p+1`, while two and three are
terminal. The exact binary and ternary budgets put the abundance of every
subtree below two. If a quotient `(2^(bu)+1)/(2^b+1)` for odd `u>1` has zero
ternary weight, its binary weight is forced to equal `b(u-1)`. When `b>4`
is four modulo five, `b+1` is composite and a Mersenne-tail estimate excludes
that quotient. Thus each such step costs one unit of ternary weight.

Four units modulo five always contain a nonempty subcollection of product
one. Pack the prime factors of `m`, counting multiplicity, into such blocks;
at most three factors remain. Start at `b=4`, where the seed 17 already costs
two units. Every subsequent full block costs one unit, as does any residual
nonempty block. This gives `Ω(m)+4 ≤ 4 W₃(2^a+1)`.

The Mersenne estimate and supporting lemmas in `FixedThreeTailBounds` and
`FixedThreeTail` are reproduced from @drdedge, PR #47497, commit f760c64526,
`sources: SevenFrontier` and `SevenComponents.no_zero_complement`. The shared
ancestor supplies `master_gen` and its path estimate. The quantitative
weight argument and the modulo-five packing above concern `v₂(a)=2`.
Ilya Baklanov's PR #48513 uses Aurifeuillean factors for `v₂(a)=1`.
-/

-- Credit: @gdyan2022
namespace FixedThreeTailBounds
open Finset

theorem sum_excess_product (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑q ∈ L, (w q - 1)) * (∏q ∈ L,w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j∈L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑j∈L,(w j-1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏j∈L,w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL,hD]

theorem gap_of_prod {L : Finset ℕ} {w : ℕ → ℚ} {x : ℚ}
    (hw : ∀ q ∈ L, 1 ≤ w q) (hx : 0 ≤ x)
    (h : 1 ≤ x*(∏q∈L,w q)) : 1-x ≤ ∑q∈L,(w q-1) := by
  let S : ℚ := ∑q∈L,(w q-1)
  let Z : ℚ := ∏q∈L,w q
  change 1-x ≤ S
  by_cases big : 1 ≤ S
  · linarith
  have hs : 0≤1-S := by linarith
  have hz : (1-S)*Z≤1 := sum_excess_product L w hw
  have z : 1-S ≤ x := calc
    1-S = (1-S)*1 := (mul_one _).symm
    _ ≤ (1-S)*(x*Z) := mul_le_mul_of_nonneg_left h hs
    _ = x*((1-S)*Z) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one _
  linarith

end FixedThreeTailBounds

namespace FixedThreeTailBounds
open Finset

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq] <;> ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

theorem mersenne_excess_sum {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end FixedThreeTailBounds
namespace FixedThreeTail
open Finset FixedThreeTailBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem no_zero_complement {T G Y : ℕ} {P : Finset ℕ}
    (large : 6≤T) (composite : ¬(T+1).Prime)
    (big : 2^T≤Y) (factor : (2^T+1)*G=2^T*Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
  let Z : ℕ := 2^T
  change (Z+1)*G=Z*Y+1 at factor
  change Z≤Y at big
  have z4 : 4≤Z := (by decide : 4≤2^6).trans (Nat.pow_le_pow_right (by decide) large)
  have yp : 0<Y := by omega
  have gy : G≤Y := by nlinarith only [factor,big,z4]
  have zy : Z*(Y-G)<G := by
    have diff : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [factor,congrArg (Z*·) diff]
  have floorP (q) (hq:q∈P) : Z<q := by
    have product : 0<∏p∈P.erase q,p := prod_pos (fun p hp=>(pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq:=balance
    rw [←mul_prod_erase P (fun p=>p+1) hq,←mul_prod_erase P (fun p=>p) hq] at eq
    have qineq : (G*(q+1))*(∏p∈P.erase q,p)≤(Y*q)*(∏p∈P.erase q,p) := by
      have step:=Nat.mul_le_mul_left (G*(q+1)) inc
      simpa only [mul_assoc] using step.trans_eq (by simpa only [mul_assoc] using eq)
    have qb:=Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have d : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [zy,qb,congrArg (·*q) d,Nat.mul_le_mul_right (Y-G) no]
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Y) : q∈({2}:Finset ℕ) := by
    obtain ⟨v,hv⟩:=power
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  let W:=fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,sub,leaf,low⟩:=master_gen (m:=0) pp only2 yp twice W
    (fun q h=>⟨one_add_le_B (pr q h).1.two_le,le_rfl⟩) (fun _ _ _ _ _ _ bad=>(bad rfl).elim)
  have allM (q) (hq:q∈L) : ∃k:ℕ,T+2≤k ∧ k%2=1 ∧ q+1=2^k := by
    have fac (p : ℕ) (hp:p.Prime) (d:p∣q+1) : p=2 := by
      by_contra no
      exact no (mem_singleton.mp (leaf q hq p hp no d))
    let k := (q+1).primeFactorsList.length
    have eq : q+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) (fun hp hd=>fac _ hp hd)
    have qprime := (pr q (sub hq)).1
    have qbig := (pr q (sub hq)).2
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert qprime using 1; omega)).2
    have kodd := pk.mod_two_eq_one_iff_ne_two.mpr (by intro e; rw [e] at eq; norm_num at eq; omega)
    have kt : T<k := by
      by_contra! no
      have le := Nat.pow_le_pow_right (by decide : 0<2) no
      have lt := floorP q (sub hq)
      change 2^T<q at lt; omega
    have ne : k≠T+1 := fun e=>composite (e ▸ pk)
    exact ⟨k,by omega,kodd,eq⟩
  have tail := mersenne_excess_sum (by omega : 2≤T+2) allM
  have wt (q) (hq:q∈L) : 1≤W q := by
    have := one_add_le_B (pr q (sub hq)).1.two_le
    dsimp [W]; linarith [show 0≤1/(q:ℚ) by positivity]
  have rhs : 1≤((G:ℚ)/Y)*(∏q∈L,W q) := by norm_num at low; linarith only [low]
  have gap:=gap_of_prod wt (show (0:ℚ)≤(G:ℚ)/Y by positivity) rhs
  have mass : (∑q∈L,(W q-1))=∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (sub hq)).2
    dsimp [W]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [mass] at gap
  have zp : (0:ℚ)<Z := by exact_mod_cast (show 0<Z by omega)
  have lower : (4:ℚ)≤Z := by exact_mod_cast z4
  have yy : (0:ℚ)<Y := by exact_mod_cast yp
  have yz : (Z:ℚ)≤Y := by exact_mod_cast big
  have eqQ : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have z8 : (8:ℚ)≤Z := by exact_mod_cast ((by decide : 8≤(2:ℕ)^6).trans (Nat.pow_le_pow_right (by decide) large))
  have identity : 1-(G:ℚ)/Y=(Y-1)/(((Z:ℚ)+1)*Y) := by
    field_simp [ne_of_gt yy,show (Z:ℚ)+1≠0 by linarith]; nlinarith only [eqQ]
  have strong : 3/(4*(Z:ℚ))<1-(G:ℚ)/Y := by
    rw [identity,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr yz) (show 0≤(Z:ℚ)-3 by linarith),
      mul_nonneg (sub_nonneg.mpr z8) (le_of_lt zp),zp]
  have denom : 0<3*(4*(Z:ℚ)-2) := by linarith
  have weak : (8:ℚ)/(3*(4*(Z:ℚ)-2))<3/(4*(Z:ℚ)) := by
    rw [div_lt_div_iff₀ denom (by positivity)]; linarith
  have zpwr : (2:ℚ)^(T+2)=4*(Z:ℚ) := by dsimp [Z]; push_cast; rw [pow_add]; ring
  rw [zpwr] at tail
  linarith only [gap,tail,strong,weak]

end FixedThreeTail

namespace FixedThreeForest

structure Rules (W : ℕ → ℕ → ℕ) : Prop where
  mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y
  two : ∀ b, W b 2 = if b=2 then 1 else 0
  three : ∀ b, W b 3 = if b=3 then 1 else 0
  shift : ∀ b p, p.Prime → 5≤p → W b p = W b (p+1) + if b=p then 1 else 0

private def grade (x : ℕ) := if x.Prime then 2*x-1 else x

/-- The list records every prime at least five in the expansion, with multiplicity. -/
theorem occurrence_list {W : ℕ → ℕ → ℕ} (h : Rules W) (n : ℕ) (hn : 0<n) :
    ∃ L : List ℕ, (∀ p ∈ L, p.Prime ∧ 5≤p) ∧
      (∀ p, p.Prime → 5≤p → L.count p = W p n) ∧
      n*(L.map (·+1)).prod = 2^(W 2 n)*3^(W 3 n)*L.prod := by
  induction n using (measure grade).wf.induction with
  | h n ih =>
    have unit (b : ℕ) : W b 1=0 := by have H:=h.mult b 1 1 (by decide) (by decide); simp at H; omega
    by_cases heq : n=1
    · subst n; exact ⟨[],by simp,by simp [unit],by simp [unit]⟩
    by_cases htwo : n=2
    · subst n
      refine ⟨[],by simp,?_,by simp [h.two]⟩
      intro p _ hp
      simp [h.two,show p≠2 by omega]
    by_cases hthree : n=3
    · subst n
      refine ⟨[],by simp,?_,by simp [h.three]⟩
      intro p _ hp
      simp [h.three,show p≠3 by omega]
    by_cases hp : n.Prime
    · have big : 5≤n := by have h4 : n ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp); omega
      have odd := hp.odd_of_ne_two htwo
      have notp : ¬(n+1).Prime := by
        apply Nat.not_prime_of_dvd_of_lt (show 2∣n+1 by obtain ⟨r,hr⟩:=odd; omega) (by decide) (by omega)
      have small : grade (n+1)<grade n := by simp only [grade,notp,hp,if_false,if_true]; omega
      obtain ⟨L,pr,cnt,bal⟩ := ih (n+1) small (by omega)
      refine ⟨n::L,?_,?_,?_⟩
      · simpa [hp,big] using pr
      · intro p pp pb
        rw [h.shift p n hp big,List.count_cons,cnt p pp pb]
        by_cases eq : p=n
        · subst p; simp
        · simp [eq,Ne.symm eq]
      · simp only [List.map_cons,List.prod_cons,h.shift 2 n hp big,h.shift 3 n hp big,
          show (2:ℕ)≠n by omega,show (3:ℕ)≠n by omega,if_false,add_zero]
        linear_combination n*bal
    · obtain ⟨a,b,han,hbn,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      have ha : 2≤a := by by_contra! H; interval_cases a <;> simp_all
      have hb : 2≤b := by by_contra! H; interval_cases b <;> simp_all
      have ga : grade a<grade n := by
        have bound := Nat.mul_le_mul_left a hb
        unfold grade; rw [if_neg hp]; split <;> omega
      have gb : grade b<grade n := by
        have bound := Nat.mul_le_mul_right b ha
        unfold grade; rw [if_neg hp]; split <;> omega
      obtain ⟨A,apr,ac,ab⟩ := ih a ga (by omega)
      obtain ⟨B,bpr,bc,bb⟩ := ih b gb (by omega)
      subst n
      refine ⟨A++B,?_,?_,?_⟩
      · intro p hp
        exact (List.mem_append.mp hp).elim (apr p) (bpr p)
      · intro p pp pb
        rw [List.count_append,ac p pp pb,bc p pp pb,h.mult p a b (by omega) (by omega)]
      · simp only [List.map_append,List.prod_append,h.mult _ a b (by omega) (by omega),pow_add]
        calc
          _ = (a*(A.map (·+1)).prod)*(b*(B.map (·+1)).prod) := by ring
          _ = _ := by rw [ab,bb]; ring

end FixedThreeForest

namespace FixedThreeForest

def mass (W : ℕ → ℕ → ℕ) (n : ℕ) := 2^(W 2 n)*3^(W 3 n)

theorem mass_ge {W} (h : Rules W) {n : ℕ} (hn : 0 < n) : n ≤ mass W n := by
  obtain ⟨L,hL,_,bal⟩ := occurrence_list h n hn
  have pos : 0 < L.prod := List.prod_pos (fun p hp => (hL p hp).1.pos)
  have shift (T : List ℕ) : T.prod ≤ (T.map (·+1)).prod := by
    induction T with
    | nil => simp
    | cons p tail ih => simpa using Nat.mul_le_mul (Nat.le_succ p) ih
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left n (shift L)).trans_eq bal) pos

theorem mass_mul {W} (h : Rules W) {m n : ℕ} (hm : m≠0) (hn : n≠0) :
    mass W (m*n)=mass W m*mass W n := by
  simp only [mass,h.mult _ _ _ hm hn,pow_add]; ring

theorem weight_mono {W} (h : Rules W) {m n : ℕ} (b : ℕ) (hn : n≠0) (hd : m ∣ n) : W b m ≤ W b n := by
  obtain ⟨r,rfl⟩:=hd
  have hm : m≠0 := fun v => hn (by simp [v])
  have hr : r≠0 := fun v => hn (by simp [v])
  rw [h.mult b _ _ hm hr]; omega

theorem local_deficiency {W} (h : Rules W) {m n : ℕ} (hn : n≠0) (hd : m ∣ n)
    (below : mass W n < 2*n) : mass W m < 2*m := by
  obtain ⟨r,rfl⟩:=hd
  have hm : m≠0 := fun v => hn (by simp [v])
  have hr : r≠0 := fun v => hn (by simp [v])
  rw [mass_mul h hm hr] at below
  exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left (mass W m) (mass_ge h hr.bot_lt)).trans_lt
    (by simpa only [Nat.mul_assoc] using below))

/-- The quotient between two nested binary seeds consumes ternary weight
whenever the smaller binary exponent plus one is composite. -/
theorem nonzero_layer {W} (h : Rules W) {m d k g : ℕ} (hm : 0 < m) (hg : g ∣ m)
    (big : 6 ≤ d) (less : d ≤ k) (composite : ¬(d+1).Prime)
    (eqn : (2^d+1)*g=2^d*2^k+1)
    (below : mass W m < 2*m) (simple : ∀ p, p.Prime → 5 ≤ p → W p m ≤ 1) :
    1 ≤ W 3 g := by
  by_contra! bad
  have hzero : W 3 g=0 := by omega
  have pg : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.mul_zero] at eqn
    omega
  have lower := mass_ge h pg
  have upper := local_deficiency h hm.ne' hg below
  simp only [mass,hzero,pow_zero,mul_one] at lower upper
  have pp : 1 < 2^d := one_lt_pow₀ (by decide) (by omega)
  have gy : g ≤ 2^k := by nlinarith only [eqn,pp]
  have yg : 2^k < 2*g := by nlinarith only [eqn,pp,pg]
  have same : W 2 g=k := by
    rcases lt_trichotomy (W 2 g) k with hl|eq|hl
    · have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show W 2 g+1 ≤ k by omega)
      rw [pow_succ] at p; omega
    · exact eq
    · have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ W 2 g by omega)
      rw [pow_succ] at p; omega
  obtain ⟨L,hL,cnt,bal⟩ := occurrence_list h g pg
  have nd : L.Nodup := List.nodup_iff_count_le_one.mpr (fun p => by
    by_cases hp : p∈L
    · obtain ⟨pr,p5⟩:=hL p hp
      rw [cnt p pr p5]
      exact (weight_mono h p hm.ne' hg).trans (simple p pr p5)
    · simp [List.count_eq_zero_of_not_mem hp])
  apply FixedThreeTail.no_zero_complement (P:=L.toFinset) big composite
    (Nat.pow_le_pow_right (by decide) less) eqn (fun q hq => by
      obtain ⟨qr,qs⟩:=hL q (List.mem_toFinset.mp hq); exact ⟨qr,by omega⟩) ⟨k,rfl⟩
  rw [List.prod_toFinset _ nd,List.prod_toFinset _ nd]
  simpa [same,hzero] using bal

end FixedThreeForest

namespace FixedThreeForest

private lemma binary_dvd (b u : ℕ) (hu : Odd u) : 2^b+1 ∣ 2^(b*u)+1 := by
  simpa only [pow_mul,one_pow] using hu.nat_add_dvd_pow_add_pow (2^b) 1

private lemma list_odd (L : List ℕ) (h : ∀ v ∈ L, Odd v) : Odd L.prod := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    exact (h p (by simp)).mul (ih fun q hq => h q (by simp [hq]))

/-- Multiplying a binary exponent by an odd factor strictly increases its
ternary weight whenever its predecessor exponent is greater than four and
is four modulo five. -/
theorem step_five {W} (h : Rules W) {M b u : ℕ} (hm : 0 < M)
    (below : mass W M < 2*M) (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1)
    (hb : 6 ≤ b) (hb5 : b%5=4) (hu : Odd u) (hu2 : 2 ≤ u)
    (contains : 2^(b*u)+1 ∣ M) :
    W 3 (2^b+1)+1 ≤ W 3 (2^(b*u)+1) := by
  obtain ⟨g,eqn⟩ := binary_dvd b u hu
  have hm5 : 5 ∣ b+1 := by omega
  have comp := Nat.not_prime_of_dvd_of_lt hm5 (by decide) (by omega)
  let k := b*(u-1)
  have hu1 : u-1+1=u := by omega
  have bk : b+k=b*u := by dsimp [k]; nlinarith only [congrArg (b*·) hu1]
  have b_le_k : b ≤ k := by dsimp [k]; exact (by simpa using Nat.mul_le_mul_left b (show 1 ≤ u-1 by omega))
  have sub : g ∣ M := (show g ∣ 2^(b*u)+1 by rw [eqn]; exact dvd_mul_left _ _).trans contains
  have layer := nonzero_layer h hm sub hb b_le_k comp
    (by rw [← pow_add,bk,eqn]) below simple
  have gpos : g≠0 := fun eq => hm.ne' (by simpa [eq] using sub)
  rw [eqn,h.mult _ _ _ (by positivity) gpos]
  omega

/-- Each additional factor congruent to one modulo five consumes a unit of
ternary weight along the divisor chain. -/
theorem block_chain {W} (h : Rules W) {M : ℕ} (hm : 0 < M)
    (below : mass W M < 2*M) (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1)
    (B : List ℕ) (good : ∀ v ∈ B, 2 ≤ v ∧ Odd v ∧ v%5=1)
    (b : ℕ) (hb : 6 ≤ b) (hb5 : b%5=4) (contains : 2^(b*B.prod)+1 ∣ M) :
    W 3 (2^b+1)+B.length ≤ W 3 (2^(b*B.prod)+1) := by
  induction B generalizing b with
  | nil => simp
  | cons v tail ih =>
    obtain ⟨v2,vo,v5⟩ := good v (by simp)
    have old (q : ℕ) (hq : q∈tail) := good q (by simp [hq])
    have mult : (b*v)%5=4 := by rw [Nat.mul_mod,hb5,v5]
    have eq : b*(v::tail).prod=(b*v)*tail.prod := by simp [Nat.mul_assoc]
    rw [eq] at contains ⊢
    have prev := (binary_dvd (b*v) tail.prod (list_odd tail fun q hq => (old q hq).2.1)).trans contains
    have step := step_five h hm below simple hb hb5 vo v2 prev
    have delayed := ih old (b*v) (by nlinarith) mult contains
    simp only [List.length_cons]; omega

end FixedThreeForest

namespace FixedThreeForest

private def eligible (p : ℕ) := 2 ≤ p ∧ Odd p ∧ p%5≠0
private def unitBlock (b : ℕ) := 2 ≤ b ∧ Odd b ∧ b%5=1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private lemma extract_four (f : Fin 4 → ℕ) (hf : ∀ i, eligible (f i)) :
    ∃ b : ℕ, ∃ R : List ℕ, unitBlock b ∧ (∀ p∈R, eligible p) ∧ R.length ≤ 3 ∧
      b*R.prod=∏ i, f i := by
  have cert : ∀ v : Fin 4 → ZMod 5, (∀ i, v i≠0) →
      ∃ s : Finset (Fin 4), s.Nonempty ∧ ∏ i∈s, v i=1 := by decide
  obtain ⟨s,ne,one⟩ := cert (fun i => (f i : ZMod 5)) (fun i h => (hf i).2.2
    (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h)))
  let b := ∏ i∈s, f i
  let R := sᶜ.toList.map f
  refine ⟨b,R,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := ne
    exact (hf i).1.trans (Nat.le_of_dvd (Finset.prod_pos (fun j _ => by have:= (hf j).1; omega))
      (Finset.dvd_prod_of_mem _ hi))
  · have allOdd (t : Finset (Fin 4)) : Odd (∏ i∈t, f i) := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih => rw [Finset.prod_insert hi]; exact (hf i).2.1.mul ih
    exact allOdd s
  · have hc : (b : ZMod 5)=1 := by simpa [b] using one
    exact (ZMod.natCast_eq_natCast_iff' b 1 5).mp (by simpa using hc)
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact hf i
  · have hl := Finset.card_compl_lt_iff_nonempty s |>.mpr ne
    simp only [R,List.length_map,Finset.length_toList,Fintype.card_fin] at hl ⊢
    omega
  · simpa [b,R,Finset.prod_map_toList] using s.prod_mul_prod_compl f

/-- Every four nonzero classes modulo five contain a nonempty subcollection
with product one. The ungrouped factors therefore number at most three. -/
private theorem pack (L : List ℕ) (hL : ∀ p∈L, eligible p) :
    ∃ B R : List ℕ, (∀ u∈B, unitBlock u) ∧ (∀ p∈R, eligible p) ∧ R.length ≤ 3 ∧
      L.length ≤ 4*B.length + R.length ∧ B.prod*R.prod=L.prod := by
  induction L with
  | nil => exact ⟨[],[],by simp,by simp,by simp,by simp,by simp⟩
  | cons z tail ih =>
    have hz := hL z (by simp)
    obtain ⟨B,R,hB,hR,rl,bound,prod⟩ := ih (fun p hp => hL p (by simp [hp]))
    by_cases small : R.length < 3
    · refine ⟨B,z::R,hB,?_,?_,?_,?_⟩
      · intro p hp; rcases List.mem_cons.mp hp with rfl | h; exact hz; exact hR p h
      · simp; omega
      · simp; omega
      · simp; linear_combination z*prod
    · obtain ⟨x,y,w,rfl⟩ : ∃ x y w, R=[x,y,w] := by
        cases R with | nil => simp at small | cons x t =>
          cases t with | nil => simp at small | cons y t =>
            cases t with | nil => simp at small | cons w t =>
              cases t with | nil => exact ⟨_,_,_,rfl⟩ | cons j t => simp at rl; omega
      let f : Fin 4 → ℕ := ![z,x,y,w]
      have hf (i : Fin 4) : eligible (f i) := by
        fin_cases i <;> simp [f] <;> first | exact hz | (apply hR; simp)
      obtain ⟨u,Q,hu,hQ,len,up⟩ := extract_four f hf
      refine ⟨u::B,Q,?_,hQ,len,?_,?_⟩
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp; exact hu; exact hB p hp
      · simp only [List.length_cons,List.length_nil] at bound ⊢; omega
      · rw [Fin.prod_univ_four] at up
        simp [f] at up
        simp only [List.prod_cons,List.prod_nil,mul_one] at prod ⊢
        calc
          u*B.prod*Q.prod = B.prod*(u*Q.prod) := by ring
          _ = _ := by rw [up]; linear_combination z*prod

end FixedThreeForest

namespace FixedThreeForest

private lemma seed17 {W} (h : Rules W) : W 3 17=2 := by
  rw [h.shift 3 17 (by decide) (by decide)]
  change W 3 (2*(3*3))+0=2
  rw [h.mult 3 2 (3*3) (by decide) (by decide), h.mult 3 3 3 (by decide) (by decide),
      h.two,h.three]
  decide

/-- The prime factors of the odd part of the binary exponent are counted
with multiplicity. The right side uses only the ternary weight of the binary
seed, and is in particular bounded by four times the fixed ternary exponent. -/
theorem binary_multiplicity {W} (h : Rules W) {a e : ℕ} (ha : a%8=4) (h5 : ¬5 ∣ a)
    (twos : W 2 (2^a+1)+W 2 (3^e+1)=a+1)
    (threes : W 3 (2^a+1)+W 3 (3^e+1)=e)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p (2^a+1)+W p (3^e+1) ≤ 1) :
    (a/4).primeFactorsList.length + 4 ≤ 4*W 3 (2^a+1) := by
  let M := (2^a+1)*(3^e+1)
  have hm : 0 < M := by dsimp [M]; positivity
  have bin : 2^a+1 ∣ M := dvd_mul_right _ _
  have sep (p : ℕ) (hp : p.Prime) (hb : 5 ≤ p) : W p M ≤ 1 := by
    simpa only [M,h.mult _ _ _ (by positivity : 2^a+1≠0) (by positivity : 3^e+1≠0)] using simple p hp hb
  have below : mass W M < 2*M := by
    simp only [mass,M,h.mult _ _ _ (by positivity : 2^a+1≠0) (by positivity : 3^e+1≠0),twos,threes,pow_succ]
    nlinarith only [show 0 < 2^a by positivity, show 0 < 3^e by positivity]
  let m := a/4
  have am : 4*m=a := by dsimp [m]; omega
  have mo : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have mp : 0 < m := mo.pos
  let L := m.primeFactorsList
  have lprod : L.prod=m := Nat.prod_primeFactorsList mp.ne'
  have el (p : ℕ) (hp : p∈L) : eligible p := by
    have pr := Nat.prime_of_mem_primeFactorsList hp
    have d := Nat.dvd_of_mem_primeFactorsList hp
    have pa : p ∣ a := am ▸ d.trans (dvd_mul_left _ _)
    refine ⟨pr.two_le,pr.odd_of_ne_two (fun eq => mo.not_two_dvd_nat (eq ▸ d)),
      fun eq => h5 ((Nat.dvd_of_mod_eq_zero eq).trans pa)⟩
  obtain ⟨B,R,good,remGood,rl,len,prod⟩:=pack L el
  have mprod : B.prod*R.prod=m := prod.trans lprod
  have bo : Odd B.prod := list_odd B (fun u hu => (good u hu).2.1)
  have ro : Odd R.prod := list_odd R (fun u hu => (remGood u hu).2.1)
  have all : (4*B.prod)*R.prod=a := by rw [Nat.mul_assoc,mprod,am]
  have initialDvd : 2^(4*B.prod)+1 ∣ 2^a+1 := all ▸ binary_dvd (4*B.prod) R.prod ro
  have start : W 3 17 ≤ W 3 (2^a+1) := weight_mono h _ (by positivity)
    ((binary_dvd 4 B.prod bo).trans initialDvd)
  rw [seed17 h] at start
  change L.length+4 ≤ 4*W 3 (2^a+1)
  cases B with
  | nil => simp only [List.length_nil] at len; omega
  | cons u us =>
    obtain ⟨u2,uo,u5⟩:=good u (by simp)
    have usg (v : ℕ) (hv : v∈us) := good v (by simp [hv])
    have eq : 4*(u::us).prod=(4*u)*us.prod := by simp [Nat.mul_assoc]
    have base : W 3 17 ≤ W 3 (2^(4*u)+1) := weight_mono h _ (by positivity) (binary_dvd 4 u uo)
    rw [seed17 h] at base
    have b5 : (4*u)%5=4 := by rw [Nat.mul_mod,u5]
    rw [eq] at initialDvd all
    have chain := block_chain h hm below sep us usg (4*u) (by omega) b5 (initialDvd.trans bin)
    simp only [List.length_cons] at len
    by_cases empty : R=[]
    · subst R; simp at all len
      rw [all] at chain
      omega
    · have rm : 2 ≤ R.prod := by
        cases R with
        | nil => contradiction
        | cons r rs =>
          have first := (remGood r (by simp)).1
          have pp := (list_odd rs (fun j hj => (remGood j (by simp [hj])).2.1)).pos
          simp only [List.prod_cons]; nlinarith
      have usmod : us.prod%5=1 := by
        have only (D : List ℕ) (hd : ∀ j∈D, j%5=1) : D.prod%5=1 := by
          induction D with
          | nil => decide
          | cons s ss ih =>
            rw [List.prod_cons,Nat.mul_mod,hd s (by simp),ih (fun j hj => hd j (by simp [hj]))]
        exact only us (fun j hj => (usg j hj).2.2)
      have ump := (list_odd us (fun j hj => (usg j hj).2.1)).pos
      have last := step_five h hm below sep (b:=(4*u)*us.prod) (u:=R.prod)
        (by nlinarith) (by rw [Nat.mul_mod,b5,usmod]) ro rm (by rwa [all])
      rw [all] at last
      omega

end FixedThreeForest



theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1.H1 := by
  intro W mul two three shift a e ha h5 twos threes simple
  exact FixedThreeForest.binary_multiplicity ⟨mul,two,three,shift⟩ ha h5 twos threes simple
