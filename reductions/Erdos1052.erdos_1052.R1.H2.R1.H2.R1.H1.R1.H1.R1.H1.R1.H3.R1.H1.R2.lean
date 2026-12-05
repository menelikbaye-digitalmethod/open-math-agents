import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @cbastean



/-! Multiplicative orders of the two prime factors of F₇ and their squares.
The primality certificates are due to the parent reduction. -/
namespace Fermat7Orders
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22


private theorem fullOrder {b m N : ℕ} (f : List ℕ) (pos : 0<N)
    (prod : f.prod=N) (pr : ∀r∈f, r.Prime)
    (full : (b:ZMod m)^N=1) (step : ∀r∈f, (b:ZMod m)^(N/r)≠1) :
    orderOf (b:ZMod m)=N := by
  apply orderOf_eq_of_pow_and_pow_div_prime pos full
  intro r hr h
  rw [←prod] at h
  obtain ⟨s,mem,d⟩ := (Prime.dvd_prod_iff hr.prime).mp h
  exact ((Nat.prime_dvd_prime_iff_eq hr (pr s mem)).mp d) ▸ step s mem

private theorem signed_period {b m N : ℕ} [NeZero m] (e : ℕ) (pos : 0<N)
    (order : orderOf (b:ZMod m)=N) (half : (b:ZMod m)^(N/2)=-1) :
    m∣b^e+1 ↔ e%N=N/2 := by
  have fin : IsOfFinOrder (b:ZMod m) := orderOf_pos_iff.mp (order ▸ pos)
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  have same := fin.pow_inj_mod (n:=e) (m:=N/2)
  rw [order,Nat.mod_eq_of_lt (by omega : N/2<N),half] at same
  exact ⟨fun h => same.mp (by linear_combination h), fun h => by rw [same.mpr h]; ring⟩


theorem first_to_second_order : orderOf ((59649589127497217:ℕ):ZMod 5704689200685129054721)=5704689200685129054720 := by
  apply fullOrder [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 12497, 733803839347] (by decide) (by decide)
  · intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with h | h | h | h | h <;> subst r
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_733803839347
  · reduce_mod_char
  · intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with h | h | h | h | h <;> subst r
    · change (59649589127497217 : ZMod 5704689200685129054721)^2852344600342564527360 ≠ 1
      have hpow : (59649589127497217 : ZMod 5704689200685129054721)^2852344600342564527360 = 5704689200685129054720 := by reduce_mod_char
      rw [hpow]; decide
    · change (59649589127497217 : ZMod 5704689200685129054721)^1901563066895043018240 ≠ 1
      have hpow : (59649589127497217 : ZMod 5704689200685129054721)^1901563066895043018240 = 2079877874432748107725 := by reduce_mod_char
      rw [hpow]; decide
    · change (59649589127497217 : ZMod 5704689200685129054721)^1140937840137025810944 ≠ 1
      have hpow : (59649589127497217 : ZMod 5704689200685129054721)^1140937840137025810944 = 5565453435745339352613 := by reduce_mod_char
      rw [hpow]; decide
    · change (59649589127497217 : ZMod 5704689200685129054721)^456484692380981760 ≠ 1
      have hpow : (59649589127497217 : ZMod 5704689200685129054721)^456484692380981760 = 1428589292460974342364 := by reduce_mod_char
      rw [hpow]; decide
    · change (59649589127497217 : ZMod 5704689200685129054721)^7774133760 ≠ 1
      have hpow : (59649589127497217 : ZMod 5704689200685129054721)^7774133760 = 107437875639986498886 := by reduce_mod_char
      rw [hpow]; decide

theorem first_to_second (e : ℕ) :
    5704689200685129054721∣59649589127497217^e+1 ↔ e%5704689200685129054720=2852344600342564527360 := by
  apply signed_period e (by decide) first_to_second_order
  change (59649589127497217 : ZMod 5704689200685129054721)^2852344600342564527360= -1
  reduce_mod_char

theorem first_to_second_square_order : orderOf ((59649589127497217:ℕ):ZMod 32543478876413536638615597248022891012387841)=32543478876413536638609892558822205883333120 := by
  apply fullOrder [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 12497, 733803839347, 5704689200685129054721] (by decide) (by decide)
  · intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with h | h | h | h | h | h <;> subst r
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_733803839347
    · exact prime_F7_2
  · reduce_mod_char
  · intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with h | h | h | h | h | h <;> subst r
    · change (59649589127497217 : ZMod 32543478876413536638615597248022891012387841)^16271739438206768319304946279411102941666560 ≠ 1
      have hpow : (59649589127497217 : ZMod 32543478876413536638615597248022891012387841)^16271739438206768319304946279411102941666560 = 32543478876413536638615597248022891012387840 := by reduce_mod_char
      rw [hpow]; decide
    · change (59649589127497217 : ZMod 32543478876413536638615597248022891012387841)^10847826292137845546203297519607401961111040 ≠ 1
      have hpow : (59649589127497217 : ZMod 32543478876413536638615597248022891012387841)^10847826292137845546203297519607401961111040 = 8099883291904585117474483310252344618440750 := by reduce_mod_char
      rw [hpow]; decide
    · change (59649589127497217 : ZMod 32543478876413536638615597248022891012387841)^6508695775282707327721978511764441176666624 ≠ 1
      have hpow : (59649589127497217 : ZMod 32543478876413536638615597248022891012387841)^6508695775282707327721978511764441176666624 = 27330912384374883190825544179237369829830256 := by reduce_mod_char
      rw [hpow]; decide
    · change (59649589127497217 : ZMod 32543478876413536638615597248022891012387841)^2604103294903859857454580504026742888960 ≠ 1
      have hpow : (59649589127497217 : ZMod 32543478876413536638615597248022891012387841)^2604103294903859857454580504026742888960 = 18604364216702135899600062066195654536500522 := by reduce_mod_char
      rw [hpow]; decide
    · change (59649589127497217 : ZMod 32543478876413536638615597248022891012387841)^44349016905353676914263413480960 ≠ 1
      have hpow : (59649589127497217 : ZMod 32543478876413536638615597248022891012387841)^44349016905353676914263413480960 = 12797336594586954891643714329259218588479870 := by reduce_mod_char
      rw [hpow]; decide
    · change (59649589127497217 : ZMod 32543478876413536638615597248022891012387841)^5704689200685129054720 ≠ 1
      have hpow : (59649589127497217 : ZMod 32543478876413536638615597248022891012387841)^5704689200685129054720 = 15023603148050698193861004638467146904707078 := by reduce_mod_char
      rw [hpow]; decide

theorem first_to_second_square (e : ℕ) :
    32543478876413536638615597248022891012387841∣59649589127497217^e+1 ↔ e%32543478876413536638609892558822205883333120=16271739438206768319304946279411102941666560 := by
  apply signed_period e (by decide) first_to_second_square_order
  change (59649589127497217 : ZMod 32543478876413536638615597248022891012387841)^16271739438206768319304946279411102941666560= -1
  reduce_mod_char

theorem second_to_first_order : orderOf ((5704689200685129054721:ℕ):ZMod 59649589127497217)=59649589127497216 := by
  apply fullOrder [2, 2, 2, 2, 2, 2, 2, 2, 2, 116503103764643] (by decide) (by decide)
  · intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with h | h <;> subst r
    · norm_num1
    · exact prime_116503103764643
  · reduce_mod_char
  · intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with h | h <;> subst r
    · change (5704689200685129054721 : ZMod 59649589127497217)^29824794563748608 ≠ 1
      have hpow : (5704689200685129054721 : ZMod 59649589127497217)^29824794563748608 = 59649589127497216 := by reduce_mod_char
      rw [hpow]; decide
    · change (5704689200685129054721 : ZMod 59649589127497217)^512 ≠ 1
      have hpow : (5704689200685129054721 : ZMod 59649589127497217)^512 = 45672487111682963 := by reduce_mod_char
      rw [hpow]; decide

theorem second_to_first (e : ℕ) :
    59649589127497217∣5704689200685129054721^e+1 ↔ e%59649589127497216=29824794563748608 := by
  apply signed_period e (by decide) second_to_first_order
  change (5704689200685129054721 : ZMod 59649589127497217)^29824794563748608= -1
  reduce_mod_char

theorem second_to_first_square_order : orderOf ((5704689200685129054721:ℕ):ZMod 3558073483079234201643166342745089)=3558073483079234141993577215247872 := by
  apply fullOrder [2, 2, 2, 2, 2, 2, 2, 2, 2, 116503103764643, 59649589127497217] (by decide) (by decide)
  · intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with h | h | h <;> subst r
    · norm_num1
    · exact prime_116503103764643
    · exact prime_F7_1
  · reduce_mod_char
  · intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with h | h | h <;> subst r
    · change (5704689200685129054721 : ZMod 3558073483079234201643166342745089)^1779036741539617070996788607623936 ≠ 1
      have hpow : (5704689200685129054721 : ZMod 3558073483079234201643166342745089)^1779036741539617070996788607623936 = 3558073483079234201643166342745088 := by reduce_mod_char
      rw [hpow]; decide
    · change (5704689200685129054721 : ZMod 3558073483079234201643166342745089)^30540589633278575104 ≠ 1
      have hpow : (5704689200685129054721 : ZMod 3558073483079234201643166342745089)^30540589633278575104 = 3386277067646321339266440493197787 := by reduce_mod_char
      rw [hpow]; decide
    · change (5704689200685129054721 : ZMod 3558073483079234201643166342745089)^59649589127497216 ≠ 1
      have hpow : (5704689200685129054721 : ZMod 3558073483079234201643166342745089)^59649589127497216 = 2320505686788302370486762535658623 := by reduce_mod_char
      rw [hpow]; decide

theorem second_to_first_square (e : ℕ) :
    3558073483079234201643166342745089∣5704689200685129054721^e+1 ↔ e%3558073483079234141993577215247872=1779036741539617070996788607623936 := by
  apply signed_period e (by decide) second_to_first_square_order
  change (5704689200685129054721 : ZMod 3558073483079234201643166342745089)^1779036741539617070996788607623936= -1
  reduce_mod_char

end Fermat7Orders
namespace Fermat7Orders

private theorem single_valuation {p v : ℕ} (prime : p.Prime) (dvd : p∣v)
    (not2 : ¬p^2∣v) (pos : 0<v) : padicValNat p v=1 := by
  let _ : Fact p.Prime := ⟨prime⟩
  have h1 : 1≤padicValNat p v := (padicValNat_dvd_iff_le pos.ne').mp (by simpa using dvd)
  have h2 : ¬2≤padicValNat p v := fun h => not2 ((padicValNat_dvd_iff_le pos.ne').mpr h)
  omega

private theorem lift_signed {b p h e : ℕ} (prime : p.Prime) (podd : p≠2)
    (hpos : 0<h) (nh : ¬p∣h) (nb : ¬p∣b) (dvd : p∣b^h+1) (sq : ¬p^2∣b^h+1)
    (res : e%(2*h)=h) : padicValNat p (b^e+1)=1+padicValNat p e := by
  let _ : Fact p.Prime := ⟨prime⟩
  let k := 2*(e/(2*h))+1
  have ek : e=h*k := by
    calc
      e = e%(2*h)+(2*h)*(e/(2*h)) := (Nat.mod_add_div e (2*h)).symm
      _ = h*k := by rw [res]; dsimp [k]; ring
  have odd : Odd k := ⟨e/(2*h),rfl⟩
  have hv := padicValNat.pow_add_pow (prime.odd_of_ne_two podd) dvd
    (fun d => nb (prime.dvd_of_dvd_pow d)) odd
  simp only [one_pow] at hv
  rw [ek,pow_mul,padicValNat.mul hpos.ne' odd.pos.ne',padicValNat.eq_zero_of_not_dvd nh,zero_add]
  rw [hv,single_valuation prime dvd sq (by positivity)]

private theorem no_cross_powers {b p e k : ℕ} (hk : 0<k)
    (abs : ¬p∣b^e+1) : ¬p^k∣b^e+1 := by
  intro d
  exact abs ((dvd_pow_self p hk.ne').trans d)

private theorem cross_powers {b p h e k : ℕ} (pr : p.Prime) (po : p≠2) (hk : 0<k)
    (hp : 0<h) (nh : ¬p∣h) (nb : ¬p∣b)
    (period : ∀u : ℕ, p∣b^u+1 ↔ u%(2*h)=h)
    (sq : ¬p^2∣b^h+1) :
    p^k∣b^e+1 ↔ e%(2*h)=h ∧ p^(k-1)∣e := by
  let _ : Fact p.Prime := ⟨pr⟩
  by_cases res : e%(2*h)=h
  · have en : e≠0 := by intro h; subst e; simp at res; omega
    have dvd : p∣b^h+1 := (period h).mpr (Nat.mod_eq_of_lt (by omega))
    rw [padicValNat_dvd_iff_le (by positivity : b^e+1≠0), lift_signed pr po hp nh nb dvd sq res,
      padicValNat_dvd_iff_le en]
    omega
  · exact iff_of_false (no_cross_powers hk (fun h => res ((period e).mp h))) (fun h => res h.1)

end Fermat7Orders

namespace Fermat7Orders
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22

/-- An exact criterion for every positive prime-power load. -/
theorem first_to_second_powers (e k : ℕ) (hk : 0<k) :
    5704689200685129054721^k∣59649589127497217^e+1 ↔ e%5704689200685129054720=2852344600342564527360 ∧ 5704689200685129054721^(k-1)∣e := by
  apply cross_powers (h:=2852344600342564527360) prime_F7_2 (by decide) hk (by decide) (by decide)
    (by intro d; exact (by decide : 5704689200685129054721≠59649589127497217) ((Nat.prime_dvd_prime_iff_eq prime_F7_2 prime_F7_1).mp d))
    first_to_second
  change ¬32543478876413536638615597248022891012387841∣59649589127497217^2852344600342564527360+1
  rw [first_to_second_square]
  decide

/-- The seventh Fermat number supplies its factor once, plus the valuation of the index. -/
theorem seed_first_to_second {a : ℕ} (ha : a%256=128) :
    padicValNat 5704689200685129054721 (2^a+1)=1+padicValNat 5704689200685129054721 a := by
  apply lift_signed (h:=128) prime_F7_2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ha


/-- An exact criterion for every positive prime-power load. -/
theorem second_to_first_powers (e k : ℕ) (hk : 0<k) :
    59649589127497217^k∣5704689200685129054721^e+1 ↔ e%59649589127497216=29824794563748608 ∧ 59649589127497217^(k-1)∣e := by
  apply cross_powers (h:=29824794563748608) prime_F7_1 (by decide) hk (by decide) (by decide)
    (by intro d; exact (by decide : 59649589127497217≠5704689200685129054721) ((Nat.prime_dvd_prime_iff_eq prime_F7_1 prime_F7_2).mp d))
    second_to_first
  change ¬3558073483079234201643166342745089∣5704689200685129054721^29824794563748608+1
  rw [second_to_first_square]
  decide

/-- The seventh Fermat number supplies its factor once, plus the valuation of the index. -/
theorem seed_second_to_first {a : ℕ} (ha : a%256=128) :
    padicValNat 59649589127497217 (2^a+1)=1+padicValNat 59649589127497217 a := by
  apply lift_signed (h:=128) prime_F7_1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ha

end Fermat7Orders
namespace Fermat7Orders

private theorem dominant_gap {b p h e E k : ℕ} (prime : p.Prime) (po : p≠2)
    (hp : k+1≤h) (hpos : 0<h) (pg : k+3≤p) (small : k≤E) (dom : e≤E)
    (nh : ¬p∣h) (nb : ¬p∣b) (per : ∀j : ℕ, p∣b^j+1 ↔ j%(2*h)=h)
    (sq : ¬p^2∣b^h+1) : k+padicValNat p (b^e+1)≤E := by
  let _ : Fact p.Prime := ⟨prime⟩
  by_cases d : p∣b^e+1
  · have res := (per e).mp d
    have base := (per h).mpr (Nat.mod_eq_of_lt (by omega))
    rw [lift_signed prime po hpos nh nb base sq res]
    have he : h≤e := res ▸ Nat.mod_le e (2*h)
    rcases lt_trichotomy e p with lt|eq|gt
    · have ed : ¬p∣e := fun hd => by have := Nat.le_of_dvd (by omega : 0<e) hd; omega
      rw [padicValNat.eq_zero_of_not_dvd ed]
      omega
    · subst e; rw [padicValNat_self]; omega
    · have bound := padicValNat_add_le_self gt
      omega
  · rw [padicValNat.eq_zero_of_not_dvd d,Nat.add_zero]
    exact small

private theorem only_two {n p b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (p2 : p≠2) (b2 : b≠2)
    (m2 : 2∈n.primeFactors) (mb : b∈n.primeFactors)
    (no : ∀ q∈n.primeFactors, q≠2 → q≠b → ¬p∣q^(n.factorization q)+1) :
    n.factorization p=padicValNat p (2^(n.factorization 2)+1)+padicValNat p (b^(n.factorization b)+1) := by
  let comp := fun q : ℕ => q^n.factorization q+1
  let v := fun q : ℕ => (comp q).factorization p
  have bal : (∏q∈n.primeFactors,comp q)=2*n := by
    simpa only [comp,Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have vals := congrArg (fun a : ℕ => a.factorization p) bal
  change (∏q∈n.primeFactors,comp q).factorization p=(2*n).factorization p at vals
  rw [Nat.factorization_prod_apply (fun q _ => (show comp q≠0 by dsimp [comp]; omega)),
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply] at vals
  have vz : (2:ℕ).factorization p=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  rw [vz,zero_add] at vals
  have sub : ({2,b} : Finset ℕ)⊆n.primeFactors := by
    intro x h; simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have freeze : (∑q∈n.primeFactors,v q)=∑q∈({2,b}:Finset ℕ),v q := by
    symm
    apply Finset.sum_subset sub
    intro q h out
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
    exact Nat.factorization_eq_zero_of_not_dvd (no q h out.1 out.2)
  change (∑q∈n.primeFactors,v q)=n.factorization p at vals
  rw [freeze,Finset.sum_insert (by simpa using Ne.symm b2),Finset.sum_singleton] at vals
  simpa only [v,comp,Nat.factorization_def _ hp] using vals.symm

private theorem dominance_route {n p b k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (p2 : p≠2) (b2 : b≠2) (m2 : 2∈n.primeFactors)
    (mb : b∈n.primeFactors) (a0 : 0<padicValNat 2 n)
    (seed : padicValNat p (2^(padicValNat 2 n)+1)=1+padicValNat p (padicValNat 2 n))
    (gap : k+padicValNat p (b^n.factorization b+1)≤n.factorization p) :
    p^(k-1)∣padicValNat 2 n ∨
      ∃q∈n.primeFactors, q≠2 ∧ q≠b ∧ p∣q^n.factorization q+1 := by
  classical
  by_cases ex : ∃q∈n.primeFactors, q≠2 ∧ q≠b ∧ p∣q^n.factorization q+1
  · exact Or.inr ex
  left
  push Not at ex
  have val := only_two hn hp p2 b2 m2 mb ex
  rw [Nat.factorization_def _ Nat.prime_two,seed] at val
  let _ : Fact p.Prime := ⟨hp⟩
  apply (padicValNat_dvd_iff_le a0.ne').mpr
  omega

end Fermat7Orders

namespace Fermat7Orders
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22

theorem first_to_second_route {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n%256=128) (hb : 59649589127497217∣n)
    (low : 8≤n.factorization 5704689200685129054721) (dom : n.factorization 59649589127497217≤n.factorization 5704689200685129054721) :
    5704689200685129054721^7∣padicValNat 2 n ∨
      ∃q∈n.primeFactors, q≠2 ∧ q≠59649589127497217 ∧ 5704689200685129054721∣q^n.factorization q+1 := by
  have pos : 0<padicValNat 2 n := by omega
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_of_one_le_padicValNat pos,hn.2.ne'⟩
  have mb := Nat.mem_primeFactors.mpr ⟨prime_F7_1,hb,hn.2.ne'⟩
  apply dominance_route (k:=8) hn prime_F7_2 (by decide) (by decide) m2 mb pos (seed_first_to_second ha)
  apply dominant_gap (h:=2852344600342564527360) prime_F7_2 (by decide) (by decide) (by decide) (by decide) low dom
    (by decide) (by intro d; exact (by decide : 5704689200685129054721≠59649589127497217) ((Nat.prime_dvd_prime_iff_eq prime_F7_2 prime_F7_1).mp d)) first_to_second
  change ¬32543478876413536638615597248022891012387841∣59649589127497217^2852344600342564527360+1
  rw [first_to_second_square]
  decide


theorem second_to_first_route {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n%256=128) (hb : 5704689200685129054721∣n)
    (low : 16≤n.factorization 59649589127497217) (dom : n.factorization 5704689200685129054721≤n.factorization 59649589127497217) :
    59649589127497217^15∣padicValNat 2 n ∨
      ∃q∈n.primeFactors, q≠2 ∧ q≠5704689200685129054721 ∧ 59649589127497217∣q^n.factorization q+1 := by
  have pos : 0<padicValNat 2 n := by omega
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_of_one_le_padicValNat pos,hn.2.ne'⟩
  have mb := Nat.mem_primeFactors.mpr ⟨prime_F7_2,hb,hn.2.ne'⟩
  apply dominance_route (k:=16) hn prime_F7_1 (by decide) (by decide) m2 mb pos (seed_second_to_first ha)
  apply dominant_gap (h:=29824794563748608) prime_F7_1 (by decide) (by decide) (by decide) (by decide) low dom
    (by decide) (by intro d; exact (by decide : 59649589127497217≠5704689200685129054721) ((Nat.prime_dvd_prime_iff_eq prime_F7_1 prime_F7_2).mp d)) second_to_first
  change ¬3558073483079234201643166342745089∣5704689200685129054721^29824794563748608+1
  rw [second_to_first_square]
  decide

end Fermat7Orders

/- A size bound on simple external suppliers of the two Fermat factors. -/
namespace Fermat7Simple
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22
private theorem box (p : ℕ) (hp : p=59649589127497217 ∨ p=5704689200685129054721) :
    ∀ (a : Fin 13) (b : Fin 3) (c d : Fin 2),
      let k := 2^a.val*31^b.val*223^c.val*607^d.val
      k<4200 → ∃ w∈([2, 3, 5, 7, 11, 13, 17, 19, 29, 47, 61, 89, 113, 733, 839, 22171, 352073, 497177, 1188247, 1274816797, 53188805419] : List ℕ), 1<w ∧ w<k*p-1 ∧ w∣k*p-1 := by
  rcases hp with rfl|rfl <;> decide +kernel

private theorem gap_from_support {m p : ℕ} (hp : p=59649589127497217 ∨ p=5704689200685129054721)
    (hpos : 0 < m) (hu : m<4200) (prime : (m*p-1).Prime)
    (hs : m.primeFactors ⊆ ({2,31,223,607} : Finset ℕ)) : False := by
  have exponent {p i : ℕ} (h : 4199 < p^i) : m.factorization p < i := by
    by_contra! hn
    have hpp : 0 < p := by
      by_contra! hz
      have he : p = 0 := by omega
      rcases i with _ | i <;> simp [he] at h
    have low := Nat.pow_le_pow_right hpp hn
    have high := Nat.ordProj_le p hpos.ne'
    omega
  have factor : (∏ p ∈ m.primeFactors,p^m.factorization p) = m := by
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hpos.ne'
  have heq := Finset.prod_subset (f := fun p => p^m.factorization p) hs (by
    intro p _ hn
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at hn
    simp [hn])
  rw [factor] at heq
  have hprod : 2^m.factorization 2 * 31^m.factorization 31 *
      223^m.factorization 223 * 607^m.factorization 607 = m := by
    simpa [mul_assoc] using heq.symm
  have h := box p hp ⟨m.factorization 2,exponent (p:=2) (i:=13) (by decide)⟩
    ⟨m.factorization 31,exponent (p:=31) (i:=3) (by decide)⟩
    ⟨m.factorization 223,exponent (p:=223) (i:=2) (by decide)⟩
    ⟨m.factorization 607,exponent (p:=607) (i:=2) (by decide)⟩
  dsimp only at h
  rw [hprod] at h
  obtain ⟨w,_,gt,lt,d⟩ := h hu
  rcases (Nat.dvd_prime prime).mp d with h1|h1 <;> omega

theorem simple_floor {n p q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x∈S ↔ x.Prime ∧ x≠2 ∧ x^2∣n) (hge : ∀ z∈S,2626≤z)
    (small : ∀ r : ℕ, r.Prime → r∣n → r<2100 →
      r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607)
    (h5 : 5∣n) (h19 : 19∣n) (h223 : 223∣n) (h607 : 607∣n)
    (hp : p=59649589127497217 ∨ p=5704689200685129054721)
    (qp : q.Prime) (qn : q∣n) (qe : n.factorization q=1) (pq : p∣q+1) :
    4200*p-1≤q := by
  obtain ⟨k,hk⟩ := pq
  have big : 608<p := by rcases hp with rfl|rfl <;> decide
  have pl : p≤q+1 := Nat.le_of_dvd (by omega) ⟨k,hk⟩
  have odd := qp.odd_of_ne_two (by omega)
  have ke : 2∣k := by
    have dd : 2∣p*k := by obtain ⟨w,hw⟩ := odd; exact ⟨w+1,by omega⟩
    exact (Nat.prime_two.dvd_mul.mp dd).resolve_left (by rcases hp with rfl|rfl <;> decide)
  have pos : 0<k := Nat.pos_of_ne_zero (fun h => Nat.succ_ne_zero q (by simpa only [h,Nat.mul_zero] using hk))
  have kq : k*p-1=q := by rw [mul_comm,←hk]; omega
  by_contra! low
  have bound : k<4200 := by
    by_contra! ge
    have := Nat.mul_le_mul_right p ge
    omega
  apply gap_from_support hp pos bound (kq ▸ qp)
  intro r hr
  have pr := Nat.prime_of_mem_primeFactors hr
  have rk := Nat.dvd_of_mem_primeFactors hr
  by_cases r2 : r=2
  · simp [r2]
  have twice := ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => r2
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp h).symm))).mul_dvd_of_dvd_of_dvd ke rk
  have rl := Nat.le_of_dvd pos twice
  have divides : r∣q+1 := hk ▸ rk.trans (dvd_mul_left k p)
  have rq : r∣q^n.factorization q+1 := by simpa only [qe,pow_one] using divides
  have rn := component_divisor hn qp qn ((Nat.coprime_primes pr Nat.prime_two).mpr r2) rq
  have collision {t : ℕ} (tp : t.Prime) (t2 : t≠2) (tn : t∣n) (tl : t≤607)
      (part : r∣t+1) : False := by
    have ex := excluded_residue_pair (d:=1) hn hS hge qp qn tp t2 tn (by omega) (by omega)
      pr r2 (by omega) part (by simpa using divides)
    exact ex (by rw [qe])
  rcases small r pr rn (by omega) with h|h|h|h|h|h|h|h
  · contradiction
  · subst r; exact (collision (by decide) (by decide) h5 (by decide) (by decide)).elim
  · subst r; exact (collision (by decide) (by decide) h19 (by decide) (by decide)).elim
  · subst r; exact (collision (by norm_num1) (by decide) h223 (by decide) (by decide)).elim
  · subst r; exact (collision (by norm_num1) (by decide) h607 (by decide) (by decide)).elim
  all_goals simp [h]

end Fermat7Simple

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R2

private theorem not_self {p e : ℕ} (hp : p.Prime) (he : 0<e) :
    ¬p∣p^e+1 := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self p he.ne')).mpr h)

/-- A high power of one of the Fermat factors divides the exponent of two. -/

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 256 = 128 →
    59649589127497217 ^ 16 ∣ n → n.factorization 59649589127497217 % 128 ≠ 64 →
    5704689200685129054721 ^ 8 ∣ n → n.factorization 5704689200685129054721 % 128 ≠ 64 →
    (59649589127497217^15∣padicValNat 2 n ∨ 5704689200685129054721^7∣padicValNat 2 n) → padicValNat 2 n ≤ A

/-- A third odd prime component supplies the Fermat factor with the larger exponent. -/

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 256 = 128 →
    59649589127497217 ^ 16 ∣ n → n.factorization 59649589127497217 % 128 ≠ 64 →
    5704689200685129054721 ^ 8 ∣ n → n.factorization 5704689200685129054721 % 128 ≠ 64 →
    (∃q∈n.primeFactors, q≠2 ∧ q≠59649589127497217 ∧ q≠5704689200685129054721 ∧
      ((n.factorization 5704689200685129054721≤n.factorization 59649589127497217 ∧ 59649589127497217∣q^n.factorization q+1 ∧ (q∈S ∨ 4200*59649589127497217-1≤q)) ∨
       (n.factorization 59649589127497217≤n.factorization 5704689200685129054721 ∧ 5704689200685129054721∣q^n.factorization q+1 ∧ (q∈S ∨ 4200*5704689200685129054721-1≤q)))) → padicValNat 2 n ≤ A

theorem recover (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1) : H1 ∧ H2 := by
  obtain ⟨A,h⟩ := parent
  constructor <;> refine ⟨A,?_⟩ <;> intro n hn nsq S support adm envelope four c3 c5 c7 c19 ext sixteen a64 c31 small c223 c607 a48 thick atLeast atMost lower witness a256 p16 p64 q8 q64 _ <;> exact h n hn nsq S support adm envelope four c3 c5 c7 c19 ext sixteen a64 c31 small c223 c607 a48 thick atLeast atMost lower witness a256 p16 p64 q8 q64

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn nsq S support adm envelope four c3 c5 c7 c19 ext sixteen a64 c31 small c223 c607 a48 thick atLeast atMost lower witness a256 p16 p64 q8 q64
  have hit := hA n hn nsq S support adm envelope four c3 c5 c7 c19 ext sixteen a64 c31 small c223 c607 a48 thick atLeast atMost lower witness a256 p16 p64 q8 q64
  have outside := hB n hn nsq S support adm envelope four c3 c5 c7 c19 ext sixteen a64 c31 small c223 c607 a48 thick atLeast atMost lower witness a256 p16 p64 q8 q64
  have ep := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22.prime_F7_1.pow_dvd_iff_le_factorization hn.2.ne').mp p16
  have eq := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22.prime_F7_2.pow_dvd_iff_le_factorization hn.2.ne').mp q8
  have pd : 59649589127497217∣n := (dvd_pow_self 59649589127497217 (by decide : 16≠0)).trans p16
  have qd : 5704689200685129054721∣n := (dvd_pow_self 5704689200685129054721 (by decide : 8≠0)).trans q8
  have supplier_size {q p : ℕ} (qm : q∈n.primeFactors) (q2 : q≠2)
      (which : p=59649589127497217 ∨ p=5704689200685129054721) (hit : p∣q^n.factorization q+1) :
      q∈S ∨ 4200*p-1≤q := by
    by_cases repeated : q∈S
    · exact Or.inl repeated
    right
    have qp := Nat.prime_of_mem_primeFactors qm
    have qn := Nat.dvd_of_mem_primeFactors qm
    have notsq : ¬q^2∣n := fun h => repeated ((support q).mpr ⟨qp,q2,h⟩)
    have nottwo : ¬2≤n.factorization q := fun h => notsq ((qp.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
    have qe : n.factorization q=1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge nottwo))
      (qp.factorization_pos_of_dvd hn.2.ne' qn)
    rw [qe,pow_one] at hit
    exact Fermat7Simple.simple_floor hn support lower small c5 c19 c223 c607 which qp qn qe hit
  rcases le_total (n.factorization 5704689200685129054721) (n.factorization 59649589127497217) with dom|dom
  · rcases Fermat7Orders.second_to_first_route hn a256 qd ep dom with high|⟨q,qm,q2,qQ,d⟩
    · exact (hit (Or.inl high)).trans (le_max_left _ _)
    · have qP : q≠59649589127497217 := by
        rintro rfl
        exact not_self OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22.prime_F7_1
          (lt_of_lt_of_le (by decide : 0<16) ep) d
      exact (outside ⟨q,qm,q2,qP,qQ,Or.inl ⟨dom,d,supplier_size qm q2 (Or.inl rfl) d⟩⟩).trans (le_max_right _ _)
  · rcases Fermat7Orders.first_to_second_route hn a256 pd eq dom with high|⟨q,qm,q2,qP,d⟩
    · exact (hit (Or.inr high)).trans (le_max_left _ _)
    · have qQ : q≠5704689200685129054721 := by
        rintro rfl
        exact not_self OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22.prime_F7_2
          (lt_of_lt_of_le (by decide : 0<8) eq) d
      exact (outside ⟨q,qm,q2,qP,qQ,Or.inr ⟨dom,d,supplier_size qm q2 (Or.inr rfl) d⟩⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R2
