import FormalConjectures.ErdosProblems.«830»

/-!
The reduction first counts pairs of divisor-sum preimages on opposite sides
of half the common sum. It then asks for a quantitative bound on that
candidate count in terms of the pairs satisfying the exact additive identity.
Pairs with a prime factor greater than x^(2/3) on both sides contribute at most
x^(2/3) to the excluded part. Pollack, Amicable numbers, arXiv:2610.05661.
-/

open scoped ArithmeticFunction.sigma Topology
open Filter Asymptotics

namespace OMA.R_Erdos830_erdos_830_parts_ii_R1

private lemma count_le (x : ℝ) (hx : 0≤x) : Erdos830.A x ≤ x := by
  classical
  let pairs := (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun (a,b) =>
    a ≤ b ∧ IsAmicable a b
  have bound : pairs.card ≤ (Finset.Icc 1 ⌊x⌋₊).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro a ha
      exact (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
    · intro p hp q hq eq
      have h₁ := (Finset.mem_filter.mp hp).2.2.left
      have h₂ := (Finset.mem_filter.mp hq).2.2.left
      change p.1=q.1 at eq
      rw [←eq] at h₂
      exact Prod.ext eq (Nat.add_left_cancel (h₁.symm.trans h₂))
  have hc : (Finset.Icc 1 ⌊x⌋₊).card = ⌊x⌋₊ := by simp
  rw [hc] at bound
  have cast : Erdos830.A x ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast bound
  exact cast.trans (Nat.floor_le hx)

private lemma arbitrary_power_iff :
    (∃ o : ℝ→ℝ, o =o[atTop] (1 : ℝ→ℝ) ∧ ∀ᶠ x in atTop, x^(1-o x)<Erdos830.A x) ↔
      ∀ ε : ℝ, 0<ε → ∀ᶠ x : ℝ in atTop, x^(1-ε)<Erdos830.A x := by
  constructor
  · rintro ⟨o, small, bound⟩ ε hε
    have vanish := (isLittleO_one_iff ℝ).mp small
    have small' := vanish.eventually_lt_const hε
    filter_upwards [bound, small', eventually_ge_atTop (1:ℝ)] with x hx ho h
    exact (Real.rpow_le_rpow_of_exponent_le h (by linarith)).trans_lt hx
  · intro powers
    let f (x : ℝ) := Real.log (Erdos830.A x) / Real.log x
    have realBounds (ε : ℝ) (hε : 0<ε) :
        ∀ᶠ x : ℝ in atTop, 1-ε < f x ∧ f x ≤ 1 := by
      filter_upwards [powers ε hε,eventually_gt_atTop (1:ℝ)] with x hx xlarge
      have xpos : 0<x := by linarith
      have apos : 0<Erdos830.A x := (Real.rpow_pos_of_pos xpos _).trans hx
      have lpos := Real.log_pos xlarge
      refine ⟨(lt_div_iff₀ lpos).mpr ?_, (div_le_iff₀ lpos).mpr ?_⟩
      · have hl := Real.log_lt_log (Real.rpow_pos_of_pos xpos (1-ε)) hx
        rw [Real.log_rpow xpos] at hl
        nlinarith only [hl]
      · rw [one_mul]
        exact Real.log_le_log apos (count_le x xpos.le)
    have limit : Tendsto f atTop (𝓝 1) := by
      refine tendsto_order.mpr ⟨?_,?_⟩
      · intro lo hlo
        have hp := realBounds (1-lo) (by linarith)
        filter_upwards [hp] with _ hx
        linarith only [hx.1]
      · intro hi hhi
        filter_upwards [realBounds 1 (by norm_num)] with _ hx
        exact hx.2.trans_lt hhi
    have hfInv : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    let o (x : ℝ) := 1-f x+(Real.log x)⁻¹
    have oLimit : Tendsto o atTop (𝓝 0) := by
      have cone : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa [o] using (cone.sub limit).add hfInv
    refine ⟨o, (isLittleO_one_iff ℝ).mpr oLimit, ?_⟩
    filter_upwards [powers 1 (by norm_num),eventually_gt_atTop (1:ℝ)] with x hx xlarge
    have xpos : 0<x := by linarith
    have apos : 0<Erdos830.A x := (Real.rpow_pos_of_pos xpos _).trans hx
    have lpos := Real.log_pos xlarge
    have hexp : Real.log x*(1-o x) = Real.log (Erdos830.A x)-1 := by
      dsimp [o,f]
      field_simp
      ring
    rw [Real.rpow_def_of_pos xpos,hexp]
    calc
      _ < Real.exp (Real.log (Erdos830.A x)) := Real.exp_lt_exp.mpr (by linarith)
      _ = _ := Real.exp_log apos

private lemma sigma_split (n : ℕ) : σ 1 n=n+(σ 1 n-n) := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  simp only [Nat.add_sub_cancel]
  omega

private lemma core_balance {a b u v : ℕ}
    (acu : a.Coprime u) (bcv : b.Coprime v) (h : IsAmicable (a*u) (b*v)) :
    let c := a*σ 1 b+b*σ 1 a
    let d := σ 1 a*σ 1 b
    let m := a*u+b*v
    let e := a*(σ 1 u-u)+b*(σ 1 v-v)
    c*m=d*m+d*e := by
  intro c d m e
  have hleft : σ 1 a*σ 1 u=m := by
    rw [←ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime acu]
    exact h.left
  have hright : σ 1 b*σ 1 v=m := by
    rw [←ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime bcv]
    exact h.right
  calc
    c*m = (a*σ 1 b)*m+(b*σ 1 a)*m := by simp only [c,add_mul]
    _ = (a*σ 1 b)*(σ 1 a*σ 1 u)+(b*σ 1 a)*(σ 1 b*σ 1 v) :=
      congrArg₂ (· + ·) (congrArg ((a*σ 1 b)*·) hleft.symm) (congrArg ((b*σ 1 a)*·) hright.symm)
    _ = d*m+d*e := by
      rw [sigma_split u, sigma_split v]
      dsimp only [d,m,e]
      ring

private lemma single_prime_extension_unique {a b p q p' q' : ℕ} (ha : 0<a) (hb : 0<b)
    (hp : p.Prime) (hq : q.Prime) (hp' : p'.Prime) (hq' : q'.Prime)
    (ap : a.Coprime p) (bq : b.Coprime q) (ap' : a.Coprime p') (bq' : b.Coprime q')
    (h : IsAmicable (a*p) (b*q)) (h' : IsAmicable (a*p') (b*q')) :
    p=p' ∧ q=q' := by
  have primeS {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
    have h := ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hp
    simpa [Finset.sum_range_succ,add_comm] using h
  have primeE {p : ℕ} (hp : p.Prime) : (σ 1 p-p)=1 := by rw [primeS hp]; omega
  let c := a*σ 1 b+b*σ 1 a
  let d := σ 1 a*σ 1 b
  let m := a*p+b*q
  let m' := a*p'+b*q'
  have eq₀ : c*m=d*m+d*(a+b) := by
    have e : c*m=d*m+d*(a*(σ 1 p-p)+b*(σ 1 q-q)) := core_balance ap bq h
    simpa only [primeE hp,primeE hq,mul_one] using e
  have eq₁ : c*m'=d*m'+d*(a+b) := by
    have e : c*m'=d*m'+d*(a*(σ 1 p'-p')+b*(σ 1 q'-q')) := core_balance ap' bq' h'
    simpa only [primeE hp',primeE hq',mul_one] using e
  have dc : d<c := by
    by_contra! low
    have hd : 0<d :=
      Nat.mul_pos (ArithmeticFunction.sigma_pos_iff.mpr ha) (ArithmeticFunction.sigma_pos_iff.mpr hb)
    have pos := Nat.mul_pos hd (Nat.add_pos_left ha b)
    have no := Nat.mul_le_mul_right m low
    omega
  have diff : (c-d)*m=(c-d)*m' := by rw [Nat.sub_mul,Nat.sub_mul,eq₀,eq₁]; omega
  have sm := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt dc) diff
  have left {p q : ℕ} (pp : p.Prime) (ap : a.Coprime p) (h : IsAmicable (a*p) (b*q)) :
      σ 1 a*(p+1)=a*p+b*q := by
    rw [←primeS pp,←ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ap]
    exact h.left
  have pp := Nat.eq_of_mul_eq_mul_left (ArithmeticFunction.sigma_pos_iff.mpr ha)
    ((left hp ap h).trans (sm.trans (left hp' ap' h').symm))
  have eqp : p=p' := by omega
  have eqq : q=q' := by
    change a*p+b*q=a*p'+b*q' at sm
    rw [eqp] at sm
    exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel sm)
  exact ⟨eqp,eqq⟩

private lemma one_large_core (x : ℝ) (hx : 1≤x) {n p : ℕ} (hn : n ∈ Finset.Icc 1 ⌊x⌋₊)
    (hp : p.Prime) (pdvd : p∣n) (large : x^((2:ℝ)/3)<(p:ℝ)) :
    ∃ a, 0<a ∧ a≤⌊x^((1:ℝ)/3)⌋₊ ∧ a.Coprime p ∧ n=a*p := by
  obtain ⟨a,eq⟩ := pdvd
  rw [mul_comm] at eq
  have ha : 0<a := by
    by_contra! na
    have ez : a=0 := by omega
    have positive := (Finset.mem_Icc.mp hn).1
    simp [eq,ez] at positive
  have x0 : 0<x := by linarith
  have hN : (n:ℝ) ≤ x :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le x0.le)
  have cap : (a:ℝ)<x^((1:ℝ)/3) := by
    by_contra! tooBig
    have small : x^((1:ℝ)/3)*x^((2:ℝ)/3) < (a:ℝ)*(p:ℝ) :=
      (mul_le_mul_of_nonneg_right tooBig (Real.rpow_nonneg x0.le _)).trans_lt
        (mul_lt_mul_of_pos_left large (Nat.cast_pos.mpr ha))
    rw [←Real.rpow_add x0,show (1:ℝ)/3+2/3=1 by norm_num,Real.rpow_one] at small
    push_cast [eq] at hN
    exact (not_lt_of_ge hN) small
  have pap : a<p := by
    exact_mod_cast cap.trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/3≤2/3)).trans_lt large)
  have cop : a.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt pap) (Nat.le_of_dvd ha h))).symm
  exact ⟨a,ha,Nat.le_floor cap.le,cop,eq⟩

/-- An injection into ordered pairs of cores, using uniqueness of the prime extension. -/
private lemma count_with_bounded_cores (S : Finset (ℕ × ℕ)) (k : ℕ)
    (amicable : ∀ r ∈ S, IsAmicable r.1 r.2)
    (facts : ∀ r ∈ S, ∃ a b p q : ℕ, 0<a ∧ a≤k ∧ 0<b ∧ b≤k ∧ p.Prime ∧ q.Prime ∧
      a.Coprime p ∧ b.Coprime q ∧ r=(a*p,b*q)) :
    S.card ≤ k*k := by
  classical
  have witness (r : S) := facts r r.property
  choose a b p q ha hak hb hbk hp hq ap bq repr using witness
  let f : S → (Finset.Icc 1 k ×ˢ Finset.Icc 1 k : Finset (ℕ×ℕ)) := fun r =>
    ⟨(a r,b r), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha r,hak r⟩, Finset.mem_Icc.mpr ⟨hb r,hbk r⟩⟩⟩
  have inj : Function.Injective f := by
    intro r s eq
    have eq' : (a r,b r)=(a s,b s) := congrArg Subtype.val eq
    have aeq := congrArg Prod.fst eq'
    have beq := congrArg Prod.snd eq'
    have ami (r : S) : IsAmicable (a r*p r) (b r*q r) := by
      have am := amicable r r.property
      simpa only [repr r] using am
    have as' := ami s
    change a r=a s at aeq
    change b r=b s at beq
    rw [←aeq,←beq] at as'
    have h := single_prime_extension_unique (ha r) (hb r) (hp r) (hq r) (hp s) (hq s)
      (ap r) (bq r) (by rw [aeq]; exact ap s) (by rw [beq]; exact bq s) (ami r) as'
    apply Subtype.ext
    rw [repr r,repr s,aeq,beq,h.1,h.2]
  simpa [Finset.card_product] using Finset.card_le_card_of_injective inj

/-- The unrestricted conjecture can discard this class at the stated power cost. -/
private lemma count_two_large_le (x : ℝ) (hx : 1≤x) (S : Finset (ℕ×ℕ))
    (amicable : ∀ r ∈ S, IsAmicable r.1 r.2)
    (box : ∀ r ∈ S, r ∈ Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊)
    (large : ∀ r ∈ S, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p∣r.1 ∧ q∣r.2 ∧
      x^((2:ℝ)/3)<(p:ℝ) ∧ x^((2:ℝ)/3)<(q:ℝ)) :
    (S.card : ℝ) ≤ x^((2:ℝ)/3) := by
  let k := ⌊x^((1:ℝ)/3)⌋₊
  have bound := count_with_bounded_cores S k amicable (by
    intro r hr
    obtain ⟨p,q,hp,hq,pdvd,qdvd,plarge,qlarge⟩ := large r hr
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (box r hr)
    obtain ⟨a,ha,ak,ap,aeq⟩ := one_large_core x hx h₁ hp pdvd plarge
    obtain ⟨b,hb,bk,bq,beq⟩ := one_large_core x hx h₂ hq qdvd qlarge
    exact ⟨a,b,p,q,ha,ak,hb,bk,hp,hq,ap,bq,Prod.ext aeq beq⟩)
  have realbound : (S.card : ℝ) ≤ (k:ℝ)*(k:ℝ) := by exact_mod_cast bound
  have xpos : 0<x := by linarith
  have fl : (k:ℝ)≤x^((1:ℝ)/3) := Nat.floor_le (Real.rpow_nonneg xpos.le _)
  exact realbound.trans (by
    rw [show (2:ℝ)/3=1/3+1/3 by ring,Real.rpow_add xpos]
    exact mul_le_mul fl fl (by positivity) (Real.rpow_nonneg xpos.le _))

open scoped Classical in
/-- Supply many equal divisor-sum candidates, with the common sum below 2x
and the entries on opposite sides of its midpoint. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    let C := ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun (a,b) =>
      σ 1 a = σ 1 b ∧ 2*a < σ 1 a ∧ σ 1 a < 2*b ∧ σ 1 a ≤ 2*⌊x⌋₊).card
    x^(2-ε) < (C : ℝ)

open scoped Classical in
/-- A large common fiber near its divisor sum supplies straddling
candidates. Both fixed multipliers have the same divisor sum, and each
is coprime to every member of the fiber. -/
theorem candidate_count_of_fiber (x : ℝ) (s : ℕ) (F : Finset ℕ)
    (cap : 504*s ≤ ⌊x⌋₊)
    (fiber : ∀ n ∈ F, 0 < n ∧ n ≤ s ∧ 9 * s < 10 * n ∧
      n.Coprime 220 ∧ n.Coprime 284 ∧ σ 1 n = s) :
    F.card * F.card ≤ ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun (a,b) =>
      σ 1 a = σ 1 b ∧ 2*a < σ 1 a ∧ σ 1 a < 2*b ∧ σ 1 a ≤ 2*⌊x⌋₊).card := by
  classical
  let f (r : ℕ×ℕ) := (220*r.1,284*r.2)
  rw [←Finset.card_product]
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp h
    obtain ⟨posU,leU,_,copU,_,sigU⟩ := fiber u hu
    obtain ⟨posV,leV,ratioV,_,copV,sigV⟩ := fiber v hv
    have valueU : σ 1 (220*u)=504*s := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime copU.symm,sigU]
      congr
    have valueV : σ 1 (284*v)=504*s := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime copV.symm,sigV]
      congr
    have uCap : 220*u≤⌊x⌋₊ := by omega
    have vCap : 284*v≤⌊x⌋₊ := by omega
    apply Finset.mem_filter.mpr
    change (220*u,284*v) ∈ Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊ ∧
      σ 1 (220*u)=σ 1 (284*v) ∧ 2*(220*u)<σ 1 (220*u) ∧
      σ 1 (220*u)<2*(284*v) ∧ σ 1 (220*u)≤2*⌊x⌋₊
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,uCap⟩,
      Finset.mem_Icc.mpr ⟨by omega,vCap⟩⟩, ?_⟩
    rw [valueU,valueV]
    omega
  · rintro ⟨u,v⟩ _ ⟨w,z⟩ _ h
    have left : 220*u=220*w := congrArg Prod.fst h
    have right : 284*v=284*z := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)

open scoped Classical in
/-- Control the loss when imposing the exact sum, aggregated over the
candidate set. The successful count only uses pairs with one smooth member. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    let box := Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊
    let C := (box.filter fun (a,b) =>
      σ 1 a = σ 1 b ∧ 2*a < σ 1 a ∧ σ 1 a < 2*b ∧ σ 1 a ≤ 2*⌊x⌋₊).card
    let R := (box.filter fun (a,b) =>
      a ≤ b ∧ IsAmicable a b ∧ ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p∣a ∧ q∣b ∧
        x^((2:ℝ)/3)<(p:ℝ) ∧ x^((2:ℝ)/3)<(q:ℝ))).card
    (C : ℝ) ≤ x^(1+ε)*(R : ℝ)

theorem main : H1 → H2 → type_of% @Erdos830.erdos_830.parts.ii := by
  intro collisions rate
  apply arbitrary_power_iff.mpr
  intro ε hε
  have δ : 0<ε/2 := by linarith
  filter_upwards [collisions (ε/2) δ, rate (ε/2) δ, eventually_gt_atTop (1:ℝ)] with x hc hr hx
  classical
  let box := Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊
  let C := (box.filter fun (a,b) =>
    σ 1 a = σ 1 b ∧ 2*a < σ 1 a ∧ σ 1 a < 2*b ∧ σ 1 a ≤ 2*⌊x⌋₊).card
  let R := (box.filter fun (a,b) =>
    a ≤ b ∧ IsAmicable a b ∧ ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p∣a ∧ q∣b ∧
      x^((2:ℝ)/3)<(p:ℝ) ∧ x^((2:ℝ)/3)<(q:ℝ))).card
  change x^(2-ε/2) < (C : ℝ) at hc
  change (C : ℝ) ≤ x^(1+ε/2)*(R : ℝ) at hr
  have xp : 0<x := by linarith
  have hprod : x^(1+ε/2)*x^(1-ε) = x^(2-ε/2) := by
    rw [←Real.rpow_add xp]
    congr 1
    ring
  have lower : x^(1-ε)<(R:ℝ) :=
    lt_of_mul_lt_mul_left (hprod.trans_lt (hc.trans_le hr)) (Real.rpow_nonneg xp.le _)
  have card_le : R ≤ (box.filter fun (a,b) => a ≤ b ∧ IsAmicable a b).card := by
    apply Finset.card_le_card
    intro r hr
    obtain ⟨hb,hab,ha,-⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hb,hab,ha⟩
  exact lower.trans_le (by exact_mod_cast card_le)

/-- The transfer hypothesis is necessary for the original lower bound, even
with the restriction to pairs having a smooth member. -/
theorem matching_rate_of_target : (type_of% @Erdos830.erdos_830.parts.ii) → H2 := by
  intro target ε hε
  let δ : ℝ := min (ε/2) (1/6)
  have hd : 0<δ := lt_min (by linarith) (by norm_num)
  have he : δ≤ε/2 := min_le_left _ _
  have hs : δ≤1/6 := min_le_right _ _
  have lower := (arbitrary_power_iff.mp target) δ hd
  have margin := (tendsto_rpow_atTop (show 0<1-δ-2/3 by linarith)).eventually_ge_atTop 2
  have scale := (tendsto_rpow_atTop (show 0<ε-δ by linarith)).eventually_ge_atTop 2
  filter_upwards [lower,margin,scale,eventually_ge_atTop (1:ℝ)] with x low marg spread hx
  classical
  let box := Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊
  let C := (box.filter fun (a,b) =>
    σ 1 a = σ 1 b ∧ 2*a < σ 1 a ∧ σ 1 a < 2*b ∧ σ 1 a ≤ 2*⌊x⌋₊).card
  let P := box.filter fun (a,b) => a ≤ b ∧ IsAmicable a b
  let large (r : ℕ×ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p∣r.1 ∧ q∣r.2 ∧
    x^((2:ℝ)/3)<(p:ℝ) ∧ x^((2:ℝ)/3)<(q:ℝ)
  let B := P.filter large
  let R := P.filter fun r => ¬ large r
  have xp : 0<x := by linarith
  have upperB : (B.card : ℝ) ≤ x^((2:ℝ)/3) := by
    apply count_two_large_le x hx B
    · intro r hr
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2
    · intro r hr
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
    · intro r hr
      exact (Finset.mem_filter.mp hr).2
  have part : (B.card:ℝ)+(R.card:ℝ)=Erdos830.A x := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=P) large
  have room : 2*x^((2:ℝ)/3) ≤ x^(1-δ) := by
    rw [show (1-δ:ℝ)=(1-δ-2/3)+(2/3) by ring, Real.rpow_add xp]
    exact mul_le_mul_of_nonneg_right marg (Real.rpow_nonneg xp.le _)
  have rest : x^(1-δ) < 2*(R.card:ℝ) := by linarith
  have hc_nat : C≤⌊x⌋₊*⌊x⌋₊ := by
    have hh : C≤box.card := Finset.card_filter_le _ _
    simpa [box,Finset.card_product] using hh
  have hc : (C:ℝ)≤x*x := by
    have fl := Nat.floor_le xp.le
    have nb : (C:ℝ)≤(⌊x⌋₊:ℝ)*(⌊x⌋₊:ℝ) := by exact_mod_cast hc_nat
    exact nb.trans (mul_le_mul fl fl (by positivity) xp.le)
  have en : 2*x*x≤x^(1+ε)*x^(1-δ) := by
    rw [←Real.rpow_add xp, show (1+ε:ℝ)+(1-δ)=(ε-δ)+2 by ring, Real.rpow_add xp]
    rw [Real.rpow_two, pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_right spread (mul_nonneg xp.le xp.le)
  have last : (C:ℝ) ≤ x^(1+ε)*(R.card:ℝ) := by
    have rr := mul_le_mul_of_nonneg_left rest.le (Real.rpow_nonneg xp.le (1+ε))
    nlinarith only [en,rr,hc]
  have names : R = box.filter (fun (a,b) => a≤b ∧ IsAmicable a b ∧ ¬ large (a,b)) := by
    ext r
    rcases r with ⟨a,b⟩
    simp only [R,P,Finset.mem_filter]
    tauto
  rw [names] at last
  exact last

end OMA.R_Erdos830_erdos_830_parts_ii_R1
