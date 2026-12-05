import OMAStatements.S_oeis_a269361

/-!
# Recurrence and local minima for the greedy fibbinary-product walk

Join two positive integers when their product has no adjacent binary ones. Multiplication
by a power of two preserves all neighbors. Greedy selection and injectivity imply that
arbitrarily late visits to a dyadic multiple of one vertex force every neighbor to occur.
Considering every shift of each neighbor propagates recurrence throughout its component.

The odd part stays 1 modulo 4. Connectivity of that residue class reduces by strong
induction to descent from odd vertices without a smaller neighbor. At most 4096 the
table gives a direct smaller neighbor except for 1 and 381, and 77–441–381 closes the
exception. The other hypothesis is that the walk returns to powers of two arbitrarily
late. Both residual hypotheses are necessary, as shown by the converse.

Source: https://oeis.org/A269361, conjecture of Antti Karttunen.
The source statement was contributed by Sudharsan Rajendiran.
Credit: @JinhyeokYun (Codex, gpt-6.2-astra).
-/

namespace FibGraph
open OMA.S_oeis_a269361

theorem fibDouble (x : ℕ) : IsFibbinary (2*x) ↔ IsFibbinary x := by
  have step (i : ℕ) : (2*x).testBit (i+1) = x.testBit i := by
    rw [Nat.testBit_succ]
    simp
  constructor
  · intro h i
    simpa only [step] using h (i+1)
  · intro h i
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i => simpa only [step] using h i

theorem fibShift (k x : ℕ) : IsFibbinary (2^k*x) ↔ IsFibbinary x := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [pow_succ', Nat.mul_assoc, fibDouble] using ih

private def ones : ℕ → ℕ
  | 0 => 0
  | t+1 => 4*ones t+1

private theorem onesGeometric (t : ℕ) : 3 * ones t + 1 = 4^t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ones, pow_succ, ← ih]; ring

private theorem onesFib (t : ℕ) : IsFibbinary (ones t) := by
  induction t with
  | zero => intro i; simp [ones]
  | succ t ih =>
    intro i
    have div : (4*ones t+1)/2 = 2*ones t := by omega
    have bit (j : ℕ) : (ones (t+1)).testBit (j+2) = (ones t).testBit j := by
      simp only [ones, Nat.testBit_succ, div, Nat.mul_div_cancel_left _ Nat.zero_lt_two]
    have bit1 : (ones (t+1)).testBit 1 = false := by
      change (4*ones t+1).testBit (0+1) = false
      rw [Nat.testBit_succ, div]
      simp [Nat.testBit_zero]
    rcases i with _ | _ | i
    · simp [bit1]
    · simp [bit1]
    · simpa only [bit] using ih i

private theorem oddMultiple {s : ℕ} (hs : Odd s) : ∃ u : ℕ, 0 < u ∧ IsFibbinary (s*u) := by
  have spos := hs.pos
  have hc : Nat.Coprime 4 (3*s) := by
    change Nat.Coprime (2^2) (3*s)
    exact (Nat.coprime_two_left.mpr ((by decide : Odd 3).mul hs)).pow_left 2
  let t := (3*s).totient
  have ht : 0 < t := Nat.totient_pos.mpr (by positivity)
  have modfour : 4^t ≡ 1 [MOD 3*s] := Nat.ModEq.pow_totient hc
  have divrep : 3*s ∣ 3*ones t := by
    have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow t 4 (by decide))).mp modfour.symm
    rw [← onesGeometric, Nat.add_sub_cancel] at h
    exact h
  have hsdiv : s ∣ ones t := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) divrep)
  obtain ⟨u,hu⟩ := hsdiv
  have powgt : 1 < 4^t := one_lt_pow₀ (by decide) ht.ne'
  have hpos := onesGeometric t
  refine ⟨u, ?_, hu ▸ onesFib t⟩
  by_contra! hz
  simp [show u=0 by omega] at hu
  omega

theorem compatibleAbove {x : ℕ} (hx : 0 < x) (B : ℕ) :
    ∃ y : ℕ, B < y ∧ IsFibbinary (x*y) := by
  obtain ⟨e,s,hs,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  obtain ⟨u,hu,hfib⟩ := oddMultiple hs
  refine ⟨2^B*u, (Nat.lt_two_pow_self.trans_le
    (Nat.le_mul_of_pos_right (2^B) hu)), ?_⟩
  rw [show (2^e*s)*(2^B*u)=2^e*(2^B*(s*u)) by ring, fibShift, fibShift]
  exact hfib

end FibGraph

namespace FibGraph
open OMA.S_oeis_a269361

private noncomputable abbrev cur (t : ℕ) : ℕ := (terms t).headD 0

private def edge (x y : ℕ) : Prop := 0 < y ∧ IsFibbinary (x*y)

private def recurring (x : ℕ) : Prop := ∀ B : ℕ, ∃ t e : ℕ, B ≤ t ∧ cur t = 2^e*x

theorem curSucc (t : ℕ) : cur (t+1) = next (terms t) := rfl

theorem nextSpec (l : List ℕ) (h : 0 < l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ IsFibbinary (l.headD 0 * next l) := by
  obtain ⟨y,hy,hfib⟩ := compatibleAbove h (l.toFinset.sup id)
  have out : y ∉ l := by
    intro hy'
    have := Finset.le_sup (f := id) (List.mem_toFinset.mpr hy')
    exact (Nat.not_le_of_lt hy) this
  exact Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ k ∉ l ∧ IsFibbinary (l.headD 0 * k)})
    ⟨y, Nat.zero_lt_of_lt hy, out, hfib⟩

theorem curPos (n : ℕ) : 0 < cur n := by
  induction n with
  | zero => decide
  | succ n ih => exact (nextSpec _ ih).1

theorem history (i j : ℕ) (hij : i ≤ j) : cur i ∈ terms j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact List.mem_cons_self
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem prior (i : ℕ) {y : ℕ} (h : y ∈ terms i) : ∃ t : ℕ, cur t = y := by
  induction i with
  | zero => exact ⟨0, by simpa [terms,cur,eq_comm] using h⟩
  | succ i ih =>
    rcases List.mem_cons.mp h with eq | old
    · exact ⟨i+1, eq.symm⟩
    · exact ih old

theorem curInjective : Function.Injective cur := by
  have neq (i j : ℕ) (hij : i < j) : cur i ≠ cur j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    intro he
    have hi := history i j (by omega)
    rw [he] at hi
    exact (nextSpec _ (curPos j)).2.1 hi
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (neq _ _ h he).elim
  · exact h
  · exact (neq _ _ h he.symm).elim

theorem neighborOccurs {x y : ℕ} (hx : recurring x) (hxy : edge x y) : ∃ t, cur t=y := by
  by_contra absent
  have fin : (cur ⁻¹' Set.Iic y).Finite := (Set.finite_Iic y).preimage curInjective.injOn
  obtain ⟨bound,hbound⟩ := fin.bddAbove
  obtain ⟨i,e,hi,he⟩ := hx (bound+1)
  have unvisited : y ∉ terms i := fun h => absent (prior _ h)
  have hf : IsFibbinary (cur i*y) := by
    rw [he, Nat.mul_assoc, fibShift]
    exact hxy.2
  have small : cur (i+1) ≤ y :=
    Nat.sInf_le (s := {k | 0 < k ∧ k ∉ terms i ∧ IsFibbinary (cur i*k)})
      ⟨hxy.1,unvisited,hf⟩
  have last : i+1 ≤ bound := hbound (show i+1 ∈ cur ⁻¹' Set.Iic y from small)
  omega

theorem recurrentNeighbor {x y : ℕ} (hx : recurring x) (hxy : edge x y) : recurring y := by
  intro B
  let M := (Finset.range (B+1)).sup cur
  have hlt : M < 2^M*y := (Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_right _ hxy.1)
  have hg : edge x (2^M*y) := by
    refine ⟨Nat.mul_pos (by positivity) hxy.1, ?_⟩
    rw [show x*(2^M*y)=2^M*(x*y) by ring, fibShift]
    exact hxy.2
  obtain ⟨t,ht⟩ := neighborOccurs hx hg
  refine ⟨t,M,?_,ht⟩
  by_contra! hsmall
  have below : cur t ≤ M := Finset.le_sup (f := cur) (Finset.mem_range.mpr (by omega))
  omega

theorem reachableRecurrent {x y : ℕ} (hx : recurring x)
    (hxy : Relation.ReflTransGen edge x y) : recurring y := by
  induction hxy with
  | refl => exact hx
  | tail _ he ih => exact recurrentNeighbor ih he

theorem reachableOccurs {x y : ℕ} (hx : recurring x) (hc : edge x x)
    (hxy : Relation.ReflTransGen edge x y) : ∃ t, cur t=y := by
  cases hxy with
  | refl => exact neighborOccurs hx hc
  | tail h he => exact neighborOccurs (reachableRecurrent hx h) he

end FibGraph

namespace FibGraph
open OMA.S_oeis_a269361

theorem fibOfMask {x : ℕ} (hx : x &&& (2*x) = 0) : IsFibbinary x := by
  rintro i ⟨ha,hb⟩
  have h := congrArg (fun z : ℕ => z.testBit (i+1)) hx
  have hprev : (2*x).testBit (i+1) = x.testBit i := by rw [Nat.testBit_succ]; simp
  simp only [Nat.testBit_and,hprev,ha,hb,Bool.true_and,Nat.zero_testBit] at h
  contradiction

theorem maskOfFib {x : ℕ} (h : IsFibbinary x) : x &&& (2*x) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    have hprev : (2*x).testBit (i+1) = x.testBit i := by rw [Nat.testBit_succ]; simp
    rw [Nat.testBit_and, hprev, Nat.zero_testBit]
    have hh := h i
    cases e : x.testBit i <;> cases f : x.testBit (i+1) <;> simp_all

private theorem no381 :
    (List.range 381).all (fun z => decide (z = 0 ∨ (381*z) &&& (2*(381*z)) ≠ 0)) = true := by
  decide +kernel

theorem min381 {z : ℕ} (hz : 0 < z) (hlt : z < 381) : ¬ IsFibbinary (381*z) := by
  intro hf
  have hh := of_decide_eq_true (List.all_eq_true.mp no381 z (List.mem_range.mpr hlt))
  exact (hh.resolve_left hz.ne') (maskOfFib hf)

private def witnessData : ℕ := 0x24911108511104904104104111512d04104102504104104101502902502502502901502502901102501108502102111101510904501508904d11504500900901111501509901500900900901101100905944d00900901104501102d02d04d11102504902d0b100544d2c10450050ad00500500500908d14100900902509100911d0b100500508d08d0910290490b50050290090050590050590bd02500900902509502500902d00900900905d0151390290154b50290290250b902904926d24905530d05d0550990610bd03100504d00500500505d01505501504d0050512a509918100500513915d0550ad0c904d1850290310510190ad04d0310290590ad00500500506102d0050a50190050150590190150b50a900d00d00500502d00d00502900d0d115100502902d02900502d00500500505d05105102915905101506500d0cd1a102902905d1b10290bd05502902900d17d01503500d00d03506900d00d01501517d02d0150150ad02d01503559d02d0310353690310b50550ad0d555531d0310ad01901905906d06101902d1650b903902d01d0e10bd0190bd0190b501d17d07101901d0b10190590590b50c906500d0650b900d00d00d0c106901d01d0310390c100d0c50390bd01d03500d00d03103101d00d00d01901901d0351a90c90190650610190610d50310bd07907d03135907d0611890dd6591850d936d00100100101907900100100d0010010011b900d0650190190191ed0410350710010010d50010010010650d901d02100d00100100101d06900100100d0010010010750d101101100d04100d04104500d1b103504506d10d04503501101107908d08d0f107108907903d01106d01d01d11107d00901d0110f50e106d0750090090010010390010010010fd04902502500900100100100907100100109500100100101d09112d0910090f904102101d01d01d08508504901124903d0110111e102500100100104501100100107900100100107d0110050f500503d0210210450510010010290010010010090090051f90a500100100100510d00100100500100100112508904515502502102102101508d01101502508901115501504d08511500909901500900901113101104508908d08902502d0050b10050a108d02500900900500500514105d0050090090050250090bd09500900904d04d09101509d05512502513d09d03100504d05503100505100500500506104d06502901903106104d0290610050050cd03101900d09d05100501500d0050190050190ad03503500d00d01501505d0cd0690350d105d01500d00d01506103506903103102d0ad06d30103901905d0190190d902d0310190e901d0710190190b50650e50cd0e10610ed01d03103505d01d00d0c500d01d01d0c906506d06101906503d0310f10c50cd0010010190010010010390190d107103500100100101d00d00100106900100100101d00d01101100d02103d02103d03901103911911901104500900901107100900100100107d01d0010010e500100100101d00901d0210990f902102103d09d00100109900100100103d04d00502104500100100100502900100100500100100109504902102102502102102101500901101504d0090110490250ad00502500908d02d00500504d02509101504909d09501503100501500501905502901902900500500501900d00501501900503500d00d01502903500d00d03501502d03515503901902d0310190cd02d07105d00d01d0310d507900d0690350190310610cd00100100101903900100100d00100100101d00d0210210350dd03d04500900900100102500100100100900901d01102500100100100509d00100100500100100104904901101100905902d04900500900500500500901504901504d00501904d02901500500505d00d05500d02d0350c100002d01d01900d00d00d03501903100100101900100100106903d01101100900100100100901100100100500100100102501101101100502902d02500504d00500500505d00d05503901901d01906500100100103501100100107900100100101500900501500500d00d03101900d00100103900100100100900900501500d00100100100500d001001005001001000

private def checkOne (t : ℕ) : Bool :=
  let y := 4*t+1
  let z := (witnessData >>> (12*t)) &&& 4095
  decide (y = 1 ∨ y = 381 ∨ (0 < z ∧ z < y ∧ (y*z) &&& (2*(y*z)) = 0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked : (List.range 1024).all checkOne = true := by
  decide +kernel

theorem smallDescent {y : ℕ} (hy : 1 < y) (hB : y ≤ 4096) (hr : y%4=1) :
    y=381 ∨ ∃ z : ℕ, 0 < z ∧ z < y ∧ IsFibbinary (y*z) := by
  have hv := List.all_eq_true.mp checked (y/4) (List.mem_range.mpr (by omega))
  unfold checkOne at hv
  have h := of_decide_eq_true hv
  rw [show 4*(y/4)+1 = y by omega] at h
  rcases h with h | h | ⟨hz,hzy,hm⟩
  · omega
  · exact Or.inl h
  · exact Or.inr ⟨_,hz,hzy,fibOfMask hm⟩

end FibGraph

namespace FibGraph
open OMA.S_oeis_a269361

theorem oddPartSplit (e : ℕ) {v : ℕ} (hv : Odd v) : oddPart (2^e*v) = v := by
  have hval : (2^e*v).factorization 2 = e := by
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hv.pos.ne']
    simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hv.not_two_dvd_nat,
      Nat.prime_two.factorization_self]
  rw [oddPart,hval,Nat.mul_div_cancel_left _ (by positivity)]

private theorem lowBits {n : ℕ} (ho : Odd n) (hf : IsFibbinary n) : n%4=1 := by
  have hfirst : n.testBit 0 = true := Nat.mod_two_eq_one_iff_testBit_zero.mp (Nat.odd_iff.mp ho)
  have hsecond := hf 0
  simp only [hfirst,true_and,Nat.testBit_succ,Nat.testBit_zero,decide_eq_true_eq] at hsecond
  have odd := Nat.odd_iff.mp ho
  omega

theorem edgePreserves {x y : ℕ} (hx : 0 < x) (hclass : oddPart x % 4 = 1)
    (h : edge x y) : oddPart y % 4 = 1 := by
  obtain ⟨e,v,hv,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  obtain ⟨j,w,hw,rfl⟩ := Nat.exists_eq_two_pow_mul_odd h.1.ne'
  rw [oddPartSplit _ hv] at hclass
  rw [oddPartSplit _ hw]
  have hf := h.2
  rw [show (2^e*v)*(2^j*w)=2^e*(2^j*(v*w)) by ring, fibShift, fibShift] at hf
  have hmod := lowBits (hv.mul hw) hf
  rwa [Nat.mul_mod,hclass,Nat.one_mul,Nat.mod_mod] at hmod

theorem follows (t : ℕ) : Relation.ReflTransGen edge 1 (cur t) := by
  induction t with
  | zero => exact .refl
  | succ t ih =>
    exact ih.tail ⟨(nextSpec _ (curPos t)).1, (nextSpec _ (curPos t)).2.2⟩

theorem inClass (t : ℕ) : oddPart (cur t) % 4 = 1 := by
  induction t with
  | zero =>
    change oddPart 1 % 4 = 1
    norm_num [oddPart]
  | succ t ih =>
    exact edgePreserves (curPos t) ih
      ⟨(nextSpec _ (curPos t)).1, (nextSpec _ (curPos t)).2.2⟩

theorem occurIff {y : ℕ} : (∃ n : ℕ, 1 ≤ n ∧ a n = y) ↔ ∃ t : ℕ, cur t=y := by
  constructor
  · rintro ⟨n,_,he⟩
    exact ⟨n-1,he⟩
  · rintro ⟨t,he⟩
    exact ⟨t+1,by omega,by simpa [a,cur] using he⟩

theorem recurrenceOfSurj (surj : ∀ y : ℕ, 0 < y → oddPart y % 4 = 1 → ∃ t, cur t=y) :
    recurring 1 := by
  intro B
  let M := (Finset.range (B+1)).sup cur
  have hodd : oddPart (2^M) = 1 := by
    simpa using oddPartSplit M (show Odd 1 by decide)
  obtain ⟨t,ht⟩ := surj (2^M) (by positivity) (by simp [hodd])
  refine ⟨t,M,?_,by simpa using ht⟩
  by_contra! hsmall
  have below : cur t ≤ M := Finset.le_sup (f := cur) (Finset.mem_range.mpr (by omega))
  have grow := Nat.lt_two_pow_self (n := M)
  omega

end FibGraph

namespace OMA.R_oeis_a269361_R1
open OMA.S_oeis_a269361 FibGraph

/-- Every remaining odd local minimum can be joined to a smaller vertex of its residue class. -/
def H1 : Prop := ∀ y : ℕ, 4096 < y → y % 4 = 1 →
    (∀ z : ℕ, 0 < z → z < y → ¬ IsFibbinary (y*z)) →
    ∃ z : ℕ, 0 < z ∧ z < y ∧ oddPart z % 4 = 1 ∧ Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u*v)) z y

/-- The greedy walk visits powers of two at arbitrarily late times. -/
def H2 : Prop := ∀ B : ℕ, ∃ t e : ℕ, B ≤ t ∧ a (t+1)=2^e

section Proof

private theorem oddPartOdd {v : ℕ} (hv : Odd v) : oddPart v = v := by
  simpa using oddPartSplit 0 hv

private theorem oddPartDouble {v : ℕ} (hv : 0 < v) : oddPart (2*v) = oddPart v := by
  obtain ⟨e,s,hs,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hv.ne'
  rw [← Nat.mul_assoc, ← pow_succ', oddPartSplit _ hs, oddPartSplit _ hs]

theorem connectedThrough (B : ℕ)
    (hbig : ∀ y : ℕ, y ≤ B → 4096 < y → y % 4 = 1 →
      (∀ z : ℕ, 0 < z → z < y → ¬ IsFibbinary (y*z)) →
      ∃ z : ℕ, 0 < z ∧ z < y ∧ oddPart z % 4 = 1 ∧ Relation.ReflTransGen edge z y) :
    ∀ y : ℕ, y ≤ B → 0 < y → oddPart y % 4 = 1 → Relation.ReflTransGen edge 1 y := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro hB hy hclass
    by_cases one : y=1
    · subst y
      exact .refl
    by_cases even : Even y
    · obtain ⟨v,hv⟩ := even
      have eq : y=2*v := by omega
      have vpos : 0<v := by omega
      have vc : oddPart v%4=1 := by rwa [eq,oddPartDouble vpos] at hclass
      have visited := ih v (by omega) (by omega) vpos vc
      obtain ⟨w,hw,hedge⟩ := compatibleAbove vpos 0
      have first : edge v w := ⟨hw,hedge⟩
      apply (visited.tail first).tail
      refine ⟨hy, ?_⟩
      rw [eq,show w*(2*v)=2*(v*w) by ring, fibDouble]
      exact hedge
    have hodd : Odd y := Nat.not_even_iff_odd.mp even
    have hr : y%4=1 := by rwa [oddPartOdd hodd] at hclass
    by_cases has : ∃ z : ℕ, 0<z ∧ z<y ∧ IsFibbinary (y*z)
    · obtain ⟨z,hz,hlt,hf⟩ := has
      have hc := edgePreserves hy hclass (show edge y z from ⟨hz,hf⟩)
      exact (ih z hlt (by omega) hz hc).tail ⟨hy, by simpa [Nat.mul_comm] using hf⟩
    by_cases low : y ≤ 4096
    · rcases smallDescent (by omega) low hr with eq | direct
      · subst y
        have small := ih 77 (by decide) (by omega) (by decide)
          (by norm_num [oddPartOdd (show Odd 77 by decide)])
        have h1 : edge 77 441 := ⟨by decide, fibOfMask (by decide)⟩
        have h2 : edge 441 381 := ⟨by decide, fibOfMask (by decide)⟩
        exact (small.tail h1).tail h2
      · exact (has direct).elim
    have no (z : ℕ) (hz : 0<z) (hl : z<y) : ¬ IsFibbinary (y*z) :=
      fun hf => has ⟨z,hz,hl,hf⟩
    obtain ⟨z,hz,hl,hc,path⟩ := hbig y hB (by omega) hr no
    exact (ih z hl (by omega) hz hc).trans path

theorem allSmallConnected {y : ℕ} (hB : y ≤ 4096) (hy : 0 < y) (hr : oddPart y % 4 = 1) :
    Relation.ReflTransGen edge 1 y :=
  connectedThrough 4096 (fun _ h low => (by omega : False).elim) y hB hy hr

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269361.main := by
  intro connected returns
  have root : recurring 1 := by simpa only [H2,recurring,a,Nat.add_sub_cancel,cur,mul_one] using returns
  have rootLoop : edge 1 1 := by
    refine ⟨by decide, ?_⟩
    intro i
    cases i <;> simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  ext y
  change (∃ n, 1 ≤ n ∧ a n=y) ↔ 1 ≤ y ∧ oddPart y % 4 = 1
  rw [occurIff]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨curPos t, inClass t⟩
  · rintro ⟨hy,hclass⟩
    exact reachableOccurs root rootLoop
      (connectedThrough y (fun z _ => connected z) y le_rfl hy hclass)

theorem converse (pred : type_of% @OMA.S_oeis_a269361.main) : H1 ∧ H2 := by
  have surj (y : ℕ) (hy : 0 < y) (hg : oddPart y % 4 = 1) : ∃ t, cur t=y := by
    apply occurIff.mp
    have hset : y ∈ {m : ℕ | 1 ≤ m ∧ oddPart m % 4 = 1} := ⟨hy,hg⟩
    rwa [← pred] at hset
  constructor
  · intro y hy hg _
    have ho : Odd y := Nat.odd_iff.mpr (by omega)
    obtain ⟨t,ht⟩ := surj y (by omega) (by rwa [oddPartOdd ho])
    refine ⟨1,by decide,by omega,by norm_num [oddPart],?_⟩
    exact ht ▸ follows t
  · simpa only [H2, recurring,a,Nat.add_sub_cancel,cur,mul_one] using recurrenceOfSurj surj

end Proof

end OMA.R_oeis_a269361_R1
