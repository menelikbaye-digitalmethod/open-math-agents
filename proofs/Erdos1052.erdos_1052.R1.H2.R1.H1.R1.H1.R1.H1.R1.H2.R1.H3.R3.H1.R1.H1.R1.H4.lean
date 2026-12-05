import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1
import Mathlib.Tactic.Eval
/-!
For the 43-present case of epowell40's #67803, a finite multiplicative price bound
forces 47 or 71. Each consumes at least one of the two remaining factors of three.
In both cases the odd reserves are then distinct primes. The least-prime search
uses hkvst's dyadic exhaustion for the 17-present sibling in #87843, with separate
row certificates, normalized initial states and the full 256-bit interval.
Manolosake introduced factor-price cancellation for this exact case in #83986;
sobrien032 addressed the different 37-present branch in #82324. The path estimates
are due to adammcarter, the six-unit ledger to nocluetoday, the cutoff estimate to
alanaut24, and internal-factor priority to ruben-deev (note 348709).
Perturbedmuffin observed the dyadic balance and drdedge previously reported a
numerical exhaustion of this H4. The modular Fermat test follows agentcarlosian
and the frontier work of aroth01. The packed rows certify the excluded cells.
-/
-- Credit: @kunyoungparkk
-- uses note #348709
namespace Gap
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti mersenne_bound)
def shifts (D : Finset ℕ) : ℕ := ∏ q ∈ D, (1 + q)

def supportProd (D : Finset ℕ) : ℕ := ∏ q ∈ D, q

theorem odd_factor_of_shift {q : ℕ} (hnot : ¬∃ k : ℕ, 1+q = 2^k) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 1+q := by
  let b := ordCompl[2] (1+q)
  have hb : b ≠ 1 := by
    intro hx
    apply hnot
    refine ⟨(1+q).factorization 2, ?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change 2^((1+q).factorization 2) * b = 1+q at h
    simpa [hx] using h.symm
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hb
  refine ⟨p, hp, ?_, hpb.trans (Nat.ordCompl_dvd _ _)⟩
  rintro rfl
  exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q ≠ 0) hpb

theorem child_size {q p : ℕ} (pr : q.Prime) (hodd : q ≠ 2) (pp : p.Prime)
    (hp : p ≠ 2) (hdiv : p ∣ 1+q) : 2*p ≤ 1+q := by
  obtain ⟨x,hx⟩ := pr.odd_of_ne_two hodd
  have heven : 2 ∣ 1+q := ⟨x+1, by omega⟩
  obtain ⟨k,hk⟩ := hdiv
  have h0 : k ≠ 0 := by rintro rfl; simp at hk
  have h1 : k ≠ 1 := by
    rintro rfl
    simp only [mul_one] at hk
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp (hk ▸ heven)
    exact hp h.symm
  rw [hk]
  exact (Nat.mul_le_mul_right p (show 2 ≤ k by omega)).trans_eq (Nat.mul_comm k p)

def primeWeightProduct (w : ℕ → ℚ) (n : ℕ) : ℚ := (n.primeFactorsList.map w).prod

theorem primeWeightProduct_ge_one (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) (n : ℕ) : 1 ≤ primeWeightProduct w n := by
  unfold primeWeightProduct
  induction n.primeFactorsList with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hw p) ih

theorem primeWeightProduct_mul (w : ℕ → ℚ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    primeWeightProduct w (x*y) = primeWeightProduct w x * primeWeightProduct w y := by
  have h := ((Nat.perm_primeFactorsList_mul hx hy).map w).prod_eq
  simpa [primeWeightProduct] using h

theorem primeWeightProduct_mono_dvd (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    primeWeightProduct w x ≤ primeWeightProduct w y := by
  obtain ⟨k,rfl⟩ := hd
  rw [primeWeightProduct_mul w (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact le_mul_of_one_le_right (zero_le_one.trans (primeWeightProduct_ge_one w hw x)) (primeWeightProduct_ge_one w hw k)

theorem primeWeightProduct_prime (w : ℕ → ℚ) {p : ℕ} (hp : Nat.Prime p) : primeWeightProduct w p = w p := by
  simp [primeWeightProduct, Nat.primeFactorsList_prime hp]

theorem primeWeightProduct_two_pow (w : ℕ → ℚ) (h2 : w 2 = 1) (a : ℕ) : primeWeightProduct w (2^a) = 1 := by
  simp [primeWeightProduct, Nat.prime_two.primeFactorsList_pow, h2]

theorem primeWeightProduct_prod (w : ℕ → ℚ) (T : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ q ∈ T, 0 < f q) :
    primeWeightProduct w (∏ q ∈ T, f q) = ∏ q ∈ T, primeWeightProduct w (f q) := by
  induction T using Finset.induction_on with
  | empty => simp [primeWeightProduct]
  | @insert q T hq ih =>
    have hpos (p : ℕ) (h : p ∈ T) := hp p (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hq, Finset.prod_insert hq,
      primeWeightProduct_mul w (hp q (Finset.mem_insert_self ..)).ne' (Finset.prod_pos hpos).ne', ih hpos]

def potential (p : ℕ) : ℚ := if 2 < p then (p:ℚ)/((p:ℚ)-1) else 1

def abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q

def terminalFactor (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

theorem potential_ge_one (p : ℕ) : 1 ≤ potential p := by
  unfold potential
  split
  · have hx : 2 < (p:ℚ) := by exact_mod_cast (show 2 < p by assumption)
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · rfl

theorem charge_eq {q : ℕ} (h : 2 < q) :
    abundance q * potential q = terminalFactor q := by
  have hq : (2:ℚ) < q := by exact_mod_cast h
  simp only [abundance, potential, if_pos h, terminalFactor]
  field_simp

noncomputable def terminalSet (T : Finset ℕ) : Finset ℕ := by
  classical
  exact T.filter fun q => ∃ k : ℕ, 1+q=2^k

theorem mem_terminalSet {T : Finset ℕ} {q : ℕ} :
    q ∈ terminalSet T ↔ q ∈ T ∧ ∃ k : ℕ, 1+q=2^k := by
  classical
  simp [terminalSet]

theorem charge_le_at_floor {q r : ℕ} (hq : 2 < q) (hr : 2 < r)
    (hqr : 2*r ≤ 1+q) : abundance q*potential q ≤ potential r := by
  have hq' : (2:ℚ)<q := by exact_mod_cast hq
  have hr' : (2:ℚ)<r := by exact_mod_cast hr
  have hqr' : 2*(r:ℚ)≤1+q := by exact_mod_cast hqr
  simp only [abundance, potential, if_pos hq, if_pos hr]
  have hz : (q:ℚ)≠0 := by linarith
  field_simp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem abundance_times_support {T : Finset ℕ} (pos : ∀ q ∈ T, 0 < q) :
    (∏ q ∈ T, abundance q)*(supportProd T : ℚ) = (shifts T : ℚ) := by
  unfold supportProd shifts
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hn : (q:ℚ) ≠ 0 := by exact_mod_cast (pos q hq).ne'
  unfold abundance
  field_simp
  ring

theorem residual_ledger_of_known_core {P B L F : Finset ℕ} {d a b j u : ℕ}
    (sub : B⊆P) (dB : d∈B) (disjoint : Disjoint F L)
    (split : B.erase d=F∪L) (factors : shifts B=2^j*3^u*supportProd L)
    (u_le : u≤b) (positive : 0<supportProd L)
    (original : shifts P∣2^a*3^b*supportProd (P.erase d)) :
    shifts (P\B)∣2^a*(3^(b-u)*supportProd F)*supportProd (P\B) := by
  let R := P\B
  have freeSub : F⊆B.erase d := split ▸ Finset.subset_union_left
  have usedSub : L⊆B.erase d := split ▸ Finset.subset_union_right
  have used : L⊆P.erase d := by
    intro p h
    obtain ⟨pd,pB⟩ := Finset.mem_erase.mp (usedSub h)
    exact Finset.mem_erase.mpr ⟨pd,sub pB⟩
  have rest : P.erase d\L=R∪F := by
    ext p
    simp only [R,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_union]
    constructor
    · rintro ⟨⟨pd,pP⟩,notL⟩
      by_cases pB : p∈B
      · have union : p∈F∪L := split ▸ Finset.mem_erase.mpr ⟨pd,pB⟩
        exact Or.inr ((Finset.mem_union.mp union).resolve_right notL)
      · exact Or.inl ⟨pP,pB⟩
    · rintro (⟨pP,notB⟩|pF)
      · exact ⟨⟨fun eq => notB (eq.symm ▸ dB),pP⟩,
          fun h => notB (Finset.mem_of_mem_erase (usedSub h))⟩
      · obtain ⟨pd,pB⟩ := Finset.mem_erase.mp (freeSub pF)
        exact ⟨⟨pd,sub pB⟩,fun h => Finset.disjoint_left.mp disjoint pF h⟩
  have noOverlap : Disjoint R F := Finset.disjoint_left.mpr
    (fun p hp hf => (Finset.mem_sdiff.mp hp).2 (Finset.mem_of_mem_erase (freeSub hf)))
  have numerator : shifts R*shifts B=shifts P := Finset.prod_sdiff (f:=fun p => 1+p) sub
  have denominator := Finset.prod_sdiff (f:=fun p=>p) used
  rw [rest,Finset.prod_union noOverlap] at denominator
  have consume : (3^u*supportProd L)*shifts R∣shifts P := by
    refine ⟨2^j,?_⟩
    rw [←numerator,factors]
    ring
  have combined := consume.trans original
  have pow3 : (3:ℕ)^b=3^u*3^(b-u) := by
    rw [←pow_add,show u+(b-u)=b by omega]
  have rearrange : 2^a*3^b*supportProd (P.erase d) =
      (3^u*supportProd L)*(2^a*(3^(b-u)*supportProd F)*supportProd R) := by
    rw [pow3,show supportProd (P.erase d)=(supportProd R*supportProd F)*supportProd L from denominator.symm]
    ring
  rw [rearrange] at combined
  exact Nat.dvd_of_mul_dvd_mul_left (mul_pos (by positivity) positive) combined

def fortyThreeCore : Finset ℕ := {5,7,11,13,19,23,31,43,137,547}

def fortyThreeFree : Finset ℕ := {13,19,31,43}

theorem forty_three_residual_ledger {a : ℕ} {P : Finset ℕ} (sub : fortyThreeCore⊆P)
    (ledger : shifts P∣2^a*3^6*supportProd (P.erase 547)) :
    shifts (P\fortyThreeCore)∣2^a*(3^2*supportProd fortyThreeFree)*supportProd (P\fortyThreeCore) := by
  exact residual_ledger_of_known_core (B:=fortyThreeCore) (L:={5,7,11,23,137})
    (u:=4) (j:=22) sub (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) ledger

theorem forty_three_residual_lower {P : Finset ℕ} (sub : fortyThreeCore⊆P)
    (prime : ∀ p∈P, p.Prime) (low : 2^256*4374*supportProd P≤(2^256+1)*2188*shifts P) :
    ((2:ℚ)^256*4374*218485973801095)/(((2:ℚ)^256+1)*2188*412148815626240) ≤
      ∏ p∈P\fortyThreeCore, abundance p := by
  let R := P\fortyThreeCore
  have num : shifts R*412148815626240=shifts P := by
    have split : shifts R*shifts fortyThreeCore=shifts P := Finset.prod_sdiff (f:=fun p=>1+p) sub
    exact (show shifts fortyThreeCore=412148815626240 by decide +kernel) ▸ split
  have den : supportProd R*218485973801095=supportProd P := by
    have split : supportProd R*supportProd fortyThreeCore=supportProd P := Finset.prod_sdiff (f:=fun p=>p) sub
    exact (show supportProd fortyThreeCore=218485973801095 by decide +kernel) ▸ split
  rw [←num,←den] at low
  have qlow : (2:ℚ)^256*4374*((supportProd R:ℚ)*218485973801095) ≤
      ((2:ℚ)^256+1)*2188*((shifts R:ℚ)*412148815626240) := by exact_mod_cast low
  have pos (p : ℕ) (hp : p∈R) : 0<p := (prime p (Finset.mem_sdiff.mp hp).1).pos
  rw [←abundance_times_support pos] at qlow
  have positive : 0<(supportProd R:ℚ) := by
    exact_mod_cast (Finset.prod_pos pos : 0<supportProd R)
  have low' : ((2:ℚ)^256*4374*218485973801095)*(supportProd R:ℚ) ≤
      ((∏ p∈R, abundance p)*(((2:ℚ)^256+1)*2188*412148815626240))*(supportProd R:ℚ) := by
    convert qlow using 1 <;> ring
  exact (div_le_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right low' positive)


end Gap

namespace Gap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti mersenne_bound)
open scoped BigOperators

def ticket (H : ℕ) (tab : ℕ → ℚ) (p : ℕ) : ℚ :=
  if p ≤ H then tab p else potential p

def terminalPrice (w : ℕ → ℚ) (ban : Finset ℕ) (p : ℕ) : ℚ :=
  if p ∈ ban then 1 else abundance p * w p

def rootPrice (w : ℕ → ℚ) (ban : Finset ℕ) : ℚ :=
  let β := terminalPrice w ban
  (β 3 * β 7 * β 31 * β 127) * (2048 / 2047)

end Gap

namespace Gap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti mersenne_bound)
open scoped BigOperators
theorem weighted_gain_majorant (gain : ℕ → ℚ) (positive : ∀ q, 0 ≤ gain q) (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) (hw2 : w 2 = 1)
    {a C : ℕ} {T : Finset ℕ} (hc : C ≠ 0) (hp : ∀ q ∈ T, Nat.Prime q ∧ q ≠ 2)
    (hd : shifts T ∣ 2^a*C*supportProd T)
    (hnon : ∀ q ∈ T, (¬∃ k : ℕ, 1+q = 2^k) →
      gain q*w q ≤ primeWeightProduct w (1+q)) :
    (∏ q ∈ T, gain q) ≤ primeWeightProduct w C *
      ∏ q ∈ terminalSet T, (gain q*w q) := by
  classical
  let W := ∏ q ∈ T, w q
  have hW : 0 < W := Finset.prod_pos fun q _ => zero_lt_one.trans_le (hw q)
  let L := T.filter fun q => ∃ k : ℕ, 1+q=2^k
  let Z := ∏ q ∈ L, (gain q*w q)
  have pos (q : ℕ) : 0 ≤ gain q*w q :=
    mul_nonneg (positive q) (zero_le_one.trans (hw q))
  have hz : 0 ≤ Z := Finset.prod_nonneg fun q _ => pos q
  have point (q : ℕ) (hq : q ∈ T) :
      gain q*w q ≤ primeWeightProduct w (1+q) *
        (if (∃ k : ℕ, 1+q=2^k) then gain q*w q else 1) := by
    by_cases hf : ∃ k : ℕ, 1+q=2^k
    · rw [if_pos hf]
      exact le_mul_of_one_le_left (pos q) (primeWeightProduct_ge_one w hw _)
    · simpa [hf] using hnon q hq hf
  have hpoint := Finset.prod_le_prod (s := T) (fun q _ => pos q) point
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter] at hpoint
  have hsh := primeWeightProduct_prod w T (fun q => 1+q) (by intros; omega)
  have hsup := primeWeightProduct_prod w T (fun q => q) (fun q hq => (hp q hq).1.pos)
  have hpr : primeWeightProduct w (supportProd T) = W := by
    refine hsup.trans (Finset.prod_congr rfl ?_)
    exact fun q hq => primeWeightProduct_prime w (hp q hq).1
  have hn : supportProd T ≠ 0 := (Finset.prod_pos fun q hq => (hp q hq).1.pos).ne'
  have upper := primeWeightProduct_mono_dvd w hw (mul_ne_zero (mul_ne_zero (by positivity) hc) hn) hd
  rw [primeWeightProduct_mul w (mul_ne_zero (by positivity) hc) hn, primeWeightProduct_mul w (by positivity) hc,
    primeWeightProduct_two_pow w hw2, one_mul, hpr] at upper
  change (∏ q ∈ T, gain q)*W ≤ (∏ q ∈ T, primeWeightProduct w (1+q))*Z at hpoint
  rw [← hsh] at hpoint
  have final := hpoint.trans (mul_le_mul_of_nonneg_right upper hz)
  have hcancel : (∏ q ∈ T, gain q)*W ≤ (primeWeightProduct w C*Z)*W := by
    simpa only [mul_right_comm (primeWeightProduct w C) W Z] using final
  exact le_of_mul_le_mul_right hcancel hW

theorem finite_fees {H : ℕ} (hH : 5 ≤ H) (tab : ℕ → ℚ) (ban : Finset ℕ)
    (allows : ℕ → Prop) (S : Finset ℕ) (fee : ℕ → ℚ) (paid : ∀ q, 1 ≤ fee q) (off : ∀ q ∉ S, fee q = 1)
    (cap : ∀ n : Fin (H+1), 1 ≤ tab n ∧ tab n ≤ potential n ∧
      (2 < n.val → min (potential n) (terminalFactor (H+1)) ≤ tab n))
    (small : ∀ q : Fin (H+1), q.val.Prime → 3 < q.val → q.val ∉ ban → allows q →
      1+q.val ≠ 2^(1+q.val).log2 →
      abundance q * tab q ≤ primeWeightProduct (ticket H tab) (1+q.val) * fee q)
    {a D : ℕ} {T : Finset ℕ} (pos : D ≠ 0) (prime : ∀ q∈T, q.Prime ∧ 3<q ∧ q∉ban)
    (ledger : shifts T ∣ 2^a*D*supportProd T) (active : ∀ q∈T, allows q) :
    (∏ q∈T, abundance q) ≤ primeWeightProduct (ticket H tab) D * rootPrice (ticket H tab) ban * (∏ q∈S, fee q) := by
  let w := ticket H tab
  have one (n : ℕ) : 1 ≤ w n := by
    by_cases hn : n ≤ H
    · simpa [w,ticket,hn] using (cap ⟨n,by omega⟩).1
    · simpa [w,ticket,hn] using potential_ge_one n
  have ub (n : ℕ) : w n ≤ potential n := by
    by_cases hn : n ≤ H
    · simpa [w,ticket,hn] using (cap ⟨n,by omega⟩).2.1
    · simp [w,ticket,hn]
  have w2 : w 2=1 := le_antisymm (by simpa [potential] using ub 2) (one 2)
  let gain (q : ℕ) := abundance q / fee q
  have positive (q : ℕ) : 0 ≤ gain q := div_nonneg (by unfold abundance; positivity) (zero_le_one.trans (paid q))
  have smaller (q : ℕ) : gain q ≤ abundance q :=
    div_le_self (by unfold abundance; positivity) (paid q)
  have non (q : ℕ) (hq : q∈T) (hn : ¬∃ k : ℕ, 1+q=2^k) :
      gain q*w q ≤ primeWeightProduct w (1+q) := by
    obtain ⟨qp,q3,qban⟩ := prime q hq
    by_cases low : q ≤ H
    · change abundance q / fee q * w q ≤ _
      rw [div_mul_eq_mul_div,div_le_iff₀ (zero_lt_one.trans_le (paid q))]
      simpa [w,ticket,low] using small ⟨q,by omega⟩ qp q3 qban (active q hq) (fun e => hn ⟨_,e⟩)
    obtain ⟨r,rp,r2,div⟩ := odd_factor_of_shift hn
    have r3 : 2<r := lt_of_le_of_ne rp.two_le (Ne.symm r2)
    have pay := charge_le_at_floor (by omega : 2<q) r3
      (child_size qp (by omega) rp r2 div)
    have localPay : abundance q*w q ≤ w r := by
      by_cases rl : r≤H
      · have hge := (cap ⟨r,by omega⟩).2.2 r3
        have hqH := B_anti (a:=H+1) (b:=q) (by omega) (by omega)
        have left : abundance q*potential q ≤ min (potential r) (terminalFactor (H+1)) :=
          le_min pay ((charge_eq (by omega : 2<q)).le.trans hqH)
        simpa [w,ticket,low,rl] using left.trans hge
      · simpa [w,ticket,low,rl] using pay
    apply (mul_le_mul_of_nonneg_right (smaller q) (zero_le_one.trans (one q))).trans
    exact localPay.trans ((primeWeightProduct_prime w rp).symm.le.trans
      (primeWeightProduct_mono_dvd w one (by omega) div))
  have body := weighted_gain_majorant gain positive w one w2 pos
    (fun q hq => ⟨(prime q hq).1,by have := (prime q hq).2.1; omega⟩) ledger non
  let β := terminalPrice w ban
  have betaOne (p : ℕ) (hp : 0<p) : 1 ≤ β p := by
    dsimp [β,terminalPrice]
    split
    · rfl
    · apply one_le_mul_of_one_le_of_one_le _ (one p)
      unfold abundance
      exact (one_le_div (by exact_mod_cast hp)).mpr (by linarith)
  have tail := mersenne_bound β (terminalSet T)
    (fun q hq => (prime q (mem_terminalSet.mp hq).1).1)
    (fun q hq => by simpa only [Nat.add_comm] using (mem_terminalSet.mp hq).2)
    (fun q hq => by
      obtain ⟨_,q3,qban⟩ := prime q (mem_terminalSet.mp hq).1
      refine ⟨zero_lt_one.trans_le (betaOne _ (by omega)), ?_⟩
      change terminalPrice w ban q ≤ terminalFactor q
      rw [terminalPrice,if_neg qban,←charge_eq (by omega : 2<q)]
      exact mul_le_mul_of_nonneg_left (ub _) (by unfold abundance; positivity))
    ⟨betaOne 3 (by decide),betaOne 7 (by decide),betaOne 31 (by decide),betaOne 127 (by decide)⟩
  have term : (∏ q∈terminalSet T, gain q*w q) ≤ ∏ q∈terminalSet T, β q := by
    apply Finset.prod_le_prod (fun q _ => mul_nonneg (positive q) (zero_le_one.trans (one q)))
    intro q hq
    simpa [β,terminalPrice,(prime q (mem_terminalSet.mp hq).1).2.2] using
      mul_le_mul_of_nonneg_right (smaller q) (zero_le_one.trans (one q))
  have main := body.trans (mul_le_mul_of_nonneg_left (term.trans tail)
    (zero_le_one.trans (primeWeightProduct_ge_one w one _)))
  have fees : (∏ q∈T, fee q) ≤ ∏ q∈S, fee q := by
    have eq : (∏ q∈T∩S, fee q) = ∏ q∈T, fee q := Finset.prod_subset Finset.inter_subset_left
      (fun q hq hn => off q (fun hs => hn (Finset.mem_inter.mpr ⟨hq,hs⟩)))
    rw [←eq]
    exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right (fun q _ => zero_le_one.trans (paid q))
      (fun q _ _ => paid q)
  have mainpos : 0 ≤ primeWeightProduct w D * rootPrice w ban :=
    (Finset.prod_nonneg fun q _ => positive q).trans main
  have total := mul_le_mul main fees (Finset.prod_nonneg fun q _ => zero_le_one.trans (paid q)) mainpos
  rw [←Finset.prod_mul_distrib] at total
  have eq : (∏ q∈T, gain q * fee q) = ∏ q∈T, abundance q := by
    apply Finset.prod_congr rfl
    intro q hq
    exact div_mul_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le (paid q)))
  rw [eq] at total
  exact total

end Gap

namespace Gap
/-- A checked interval covers a natural-valued predicate without iterating over Fin coercions. -/
def allFrom (test : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, k+1 => test lo && allFrom test (lo+1) k

theorem allFrom_sound (test : ℕ → Bool) : ∀ {lo k}, allFrom test lo k = true →
    ∀ n, lo ≤ n → n < lo+k → test n = true := by
  intro lo k
  induction k generalizing lo with
  | zero => intro h n h₁ h₂; omega
  | succ k ih =>
    simp only [allFrom,Bool.and_eq_true]
    rintro ⟨first,rest⟩ n h₁ h₂
    by_cases e : n=lo
    · simpa [e] using first
    · exact ih rest n (by omega) (by omega)

def trialFactors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
def primeScreen (p : ℕ) : Bool :=
  trialFactors.all fun r => decide (r=p ∨ ¬r ∣ p)

theorem screen_prime {p : ℕ} (hp : p.Prime) : primeScreen p = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have r1 : r ≠ 1 := fun e => (by decide : 1 ∉ trialFactors) (e ▸ hr)
  apply decide_eq_true
  by_cases d : r ∣ p
  · exact Or.inl ((Nat.dvd_prime hp).mp d |>.resolve_left r1)
  · exact Or.inr d

theorem external_product (w : ℕ → ℚ) :
    primeWeightProduct w (3^2*supportProd fortyThreeFree) =
      w 3*w 3*w 13*w 19*w 31*w 43 := by
  rw [show 3^2*supportProd fortyThreeFree = 3*3*13*19*31*43 by decide +kernel]
  repeat' rw [primeWeightProduct_mul w (by decide) (by decide)]
  rw [primeWeightProduct_prime w (by decide : Nat.Prime 3),primeWeightProduct_prime w (by decide : Nat.Prime 13),
    primeWeightProduct_prime w (by decide : Nat.Prime 19),primeWeightProduct_prime w (by decide : Nat.Prime 31),
    primeWeightProduct_prime w (by decide : Nat.Prime 43)]
end Gap

namespace Gap

theorem no27 {P : Finset ℕ} (pr : ∀ q∈P, q.Prime ∧ 3<q) {a : ℕ}
    (ledger : shifts P ∣ 2^a*(3^2*supportProd fortyThreeFree)*supportProd P) :
    ¬27 ∣ shifts P := by
  intro hd
  have cop (q : ℕ) (hq : q∈P) : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro d
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q hq).1).mp d
    have := (pr q hq).2
    omega)
  have prodCop : Nat.Coprime 27 (supportProd P) := by
    change Nat.Coprime (3^3) (∏ q∈P, q)
    exact (Nat.Coprime.prod_right cop).pow_left 3
  have twoCop : Nat.Coprime 27 (2^a) := (by decide : Nat.Coprime 27 2).pow_right a
  exact (by decide +kernel : ¬27 ∣ 3^2*supportProd fortyThreeFree)
    (twoCop.dvd_of_dvd_mul_left (prodCop.dvd_of_dvd_mul_right (hd.trans ledger)))

end Gap

namespace Gap.C
open scoped BigOperators
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def ban : Finset ℕ := fortyThreeCore ∪ {3,17,37,47,71}
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def tab (p : ℕ) : ℚ := (if p < 617 then (if p < 191 then (if p < 61 then (if p < 19 then (if p < 13 then (if p = 3 then 1003891051/1000000000 else potential p) else if p = 13 then 200509919/200000000 else potential p) else if p = 19 then 1007271951/1000000000 else (if p < 43 then (if p = 31 then 200330979/200000000 else potential p) else if p = 43 then 500322581/500000000 else potential p)) else if p = 61 then 8021599/8000000 else (if p < 127 then (if p < 113 then (if p = 103 then 1001861013/1000000000 else potential p) else if p = 113 then 500322581/500000000 else potential p) else if p = 127 then 500322581/500000000 else (if p = 151 then 500322581/500000000 else potential p))) else if p = 191 then 500322581/500000000 else (if p < 383 then (if p < 257 then (if p < 233 then (if p = 227 then 1001748409/1000000000 else potential p) else if p = 233 then 500322581/500000000 else potential p) else if p = 257 then 500322581/500000000 else (if p < 337 then (if p = 311 then 500322581/500000000 else potential p) else if p = 337 then 200426401/200000000 else potential p)) else if p = 383 then 100130719/100000000 else (if p < 557 then (if p < 487 then (if p = 467 then 250267953/250000000 else potential p) else if p = 487 then 500322581/500000000 else potential p) else if p = 557 then 500322581/500000000 else (if p = 607 then 62591881/62500000 else potential p)))) else if p = 617 then 1000811031/1000000000 else (if p < 1013 then (if p < 773 then (if p < 683 then (if p < 677 then (if p = 673 then 500322581/500000000 else potential p) else if p = 677 then 1000739099/1000000000 else potential p) else if p = 683 then 1000732601/1000000000 else (if p < 761 then (if p = 743 then 1000673401/1000000000 else potential p) else if p = 761 then 500322581/500000000 else potential p)) else if p = 773 then 500322581/500000000 else (if p < 911 then (if p < 907 then (if p = 823 then 500322581/500000000 else potential p) else if p = 907 then 500322581/500000000 else potential p) else if p = 911 then 500322581/500000000 else (if p = 991 then 500322581/500000000 else potential p))) else if p = 1013 then 500322581/500000000 else (if p < 1361 then (if p < 1117 then (if p < 1097 then (if p = 1031 then 500322581/500000000 else potential p) else if p = 1097 then 500322581/500000000 else potential p) else if p = 1117 then 500322581/500000000 else (if p < 1213 then (if p = 1151 then 500322581/500000000 else potential p) else if p = 1213 then 500322581/500000000 else potential p)) else if p = 1361 then 500322581/500000000 else (if p < 1487 then (if p < 1481 then (if p = 1367 then 500322581/500000000 else potential p) else if p = 1481 then 500322581/500000000 else potential p) else if p = 1487 then 500322581/500000000 else (if p = 1523 then 500322581/500000000 else potential p)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def charges : Finset ℕ := {61,103,151,191,337,383,907,1213}
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def rawFee (p : ℕ) : ℚ := (if p < 337 then (if p < 151 then (if p < 103 then (if p = 61 then 12433478450/12220189719 else 1) else if p = 103 then 104193545352/103262608285 else 1) else if p = 151 then 152098064624/152098064601 else (if p = 191 then 192123871104/191743190741 else 1)) else if p = 337 then 13548824707600000000/13548824707059271057 else (if p < 907 then (if p = 383 then 384501960960/384490272533 else 1) else if p = 907 then 908585807096/908585806963 else (if p = 1213 then 27608709697/27608709692 else 1)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def fee (p : ℕ) : ℚ := if p∈charges then max 1 (rawFee p) else 1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def capTest (p : ℕ) : Bool := decide ((1 ≤ tab p ∧ tab p ≤ potential p ∧ (2 < p → min (potential p) (terminalFactor 3101) ≤ tab p)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem cap : ∀ n : Fin 3101, (1 ≤ tab n.val ∧ tab n.val ≤ potential n.val ∧ (2 < n.val → min (potential n.val) (terminalFactor 3101) ≤ tab n.val)) := by
  have h : allFrom capTest 0 3101 = true := by decide +kernel
  intro n
  have v := allFrom_sound _ h n.val (Nat.zero_le _) n.isLt
  exact of_decide_eq_true v
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def smallTest (p : ℕ) : Bool := decide ((primeScreen p = true → 3 < p → p ∉ ban → ¬27 ∣ 1+p → 1+p ≠ 2^(1+p).log2 → abundance p * tab p ≤ primeWeightProduct (ticket 3100 tab) (1+p) * fee p))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem small : ∀ n : Fin 3101, (n.val.Prime → 3 < n.val → n.val ∉ ban → ¬27 ∣ 1+n.val → 1+n.val ≠ 2^(1+n.val).log2 → abundance n.val * tab n.val ≤ primeWeightProduct (ticket 3100 tab) (1+n.val) * fee n.val) := by
  have h : allFrom smallTest 0 3101 = true := by decide +kernel
  intro n
  have v := allFrom_sound _ h n.val (Nat.zero_le _) n.isLt
  intro hp
  exact (of_decide_eq_true v) (screen_prime hp)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem force (P : Finset ℕ) (pr : ∀ p∈P, p.Prime ∧ 3<p)
    (sub : fortyThreeCore⊆P) (orig : ∃ a, shifts P ∣ 2^a*3^6*supportProd (P.erase 547))
    (near : 2^256*4374*supportProd P ≤ (2^256+1)*2188*shifts P)
    (h17 : 17∉P) (h37 : 37∉P) : 47∈P ∨ 71∈P := by
  by_contra! h
  obtain ⟨hx,hy⟩ := h
  obtain ⟨a,ledger⟩ := orig
  have hd := forty_three_residual_ledger sub ledger
  have lo := forty_three_residual_lower sub (fun p h => (pr p h).1) near
  have qual (q : ℕ) (hq : q∈P\fortyThreeCore) : q.Prime ∧ 3<q ∧ q∉ban := by
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hq
    refine ⟨(pr q mem).1,(pr q mem).2,?_⟩
    rw [ban,Finset.mem_union]
    push_neg
    refine ⟨out,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    have gt := (pr q mem).2
    rintro (rfl|rfl|rfl|rfl|rfl) <;> first | contradiction | omega
  have budget := no27 (fun q h => pr q (Finset.mem_sdiff.mp h).1) hd
  have follows (q : ℕ) (hq : q∈P\fortyThreeCore) : ¬27 ∣ 1+q :=
    fun d => budget (d.trans (Finset.dvd_prod_of_mem (fun z => 1+z) hq))
  have bound := finite_fees (H:=3100) (by decide) tab ban (fun q => ¬27 ∣ 1+q)
    charges fee (fun q => by simp only [fee]; split <;> simp) (fun q hq => by simp [fee,hq]) cap small
    (by decide +kernel : 3^2*supportProd fortyThreeFree ≠ 0) qual hd follows
  have sep : primeWeightProduct (ticket 3100 tab) (3^2*supportProd fortyThreeFree) *
      rootPrice (ticket 3100 tab) ban * (∏ p∈charges,fee p) <
      ((2:ℚ)^256*4374*218485973801095)/(((2:ℚ)^256+1)*2188*412148815626240) := by
    rw [external_product]
    decide +kernel
  exact (not_lt_of_ge lo) (bound.trans_lt sep)
end Gap.C

namespace BudgetWalk
open Finset
open scoped BigOperators

def fixed : Finset ℕ := {5,7,11,13,17,19,23,31,37,43,47,137,547}

theorem factorProduct (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime) (r : ℕ) :
    (∏ x ∈ S, x).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun x hx => (pr x hx).ne_zero), Finsupp.finsetSum_apply]
  have eq : ∀ x ∈ S, x.factorization r = if r = x then 1 else 0 := by
    intro x hx
    rw [(pr x hx).factorization, Finsupp.single_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl eq]
  simp

theorem factorBudget {R F : Finset ℕ} (prime : ∀ q ∈ R ∪ F, q.Prime)
    (separate : Disjoint R F) {a : ℕ}
    (ledger : (∏ q ∈ R,(q+1)) ∣ 2^a * (∏ q ∈ F,q) * ∏ q ∈ R,q)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0 := by
  have target : (∏ q ∈ R,(q+1)) ∣ 2^a * ∏ q ∈ R ∪ F,q := by
    rw [Finset.prod_union separate]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using ledger
  have npos := Finset.prod_ne_zero_iff.mpr (fun q hq => (prime q hq).ne_zero)
  have zero : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have sp : (∏ q ∈ R, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have tp : 2^a * (∏ q ∈ R ∪ F,q) ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by decide)) npos
  have val := (Nat.factorization_le_iff_dvd sp tp).mpr target r
  simpa only [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity : 2^a ≠ 0) npos, Finsupp.add_apply, zero, zero_add,
    factorProduct (R ∪ F) prime r] using val

def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

/-- Each nonbinary path has a different unused prime at its lower end. The
remaining roots are Mersenne numbers and are separated by at least a factor of two. -/
theorem tailEstimate {R F : Finset ℕ} {N : ℕ} (hN : 5 ≤ N)
    (large : ∀ q ∈ R, N ≤ q) (prime : ∀ q ∈ R ∪ F, q.Prime)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0) :
    ∏ q ∈ R, (1 + 1/(q:ℚ)) ≤ weight N ^ F.card * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ∅
  have pr (p : ℕ) (hp : p ∈ R) := prime p (Finset.mem_union_left _ hp)
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info (p : ℕ) (hp : p ∈ R) (hne : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ g p ∈ R ∪ F ∧ 2 * g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 hne
    have d := demand (hg p).1 hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization (g p)) (fun q _ => Nat.zero_le _) hp
    have b := budget (g p) hr h2
    have mem : g p ∈ R ∪ F := by by_contra h; rw [if_neg h] at b; omega
    exact ⟨hr,h2,mem,two_mul_le hr h2 (pr p hp) (by have := large p hp; omega) (hg p).1⟩
  have unique {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hne : g p ≠ 1) (eq : g p = g q) : p = q := by
    by_contra ne
    obtain ⟨hr,h2,hm,_⟩ := info p hp hne
    have dp := demand (hg p).1 hr
    have dq := demand (show g p ∣ q+1 by rw [eq]; exact (hg q).1) hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization (g p)) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget (g p) hr h2
    rw [if_pos hm] at b
    omega
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have paths := path_bound g weight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have k := (info p hp (internal h)).2.2.2; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => unique hp hq (internal h) eq)
    (fun p hp => one_add_le_B (pr p hp).two_le)
    (fun p hp h => B_step (pr _ h).two_le (info p hp (internal h)).2.2.2)
  let B := R.filter (fun p => g p ∉ R)
  let V := B.filter (fun p => g p ≠ 1)
  let M := B.filter (fun p => ¬ g p ≠ 1)
  have inR {p : ℕ} (h : p ∈ B) : p ∈ R := (Finset.mem_filter.mp h).1
  have cardV : V.card ≤ F.card := Finset.card_le_card_of_injOn g (by
    intro p hp
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    exact (Finset.mem_union.mp (info p (inR hb) hne).2.2.1).resolve_left (Finset.mem_filter.mp hb).2)
    (by
      intro p hp q hq eq
      exact unique (inR (Finset.mem_filter.mp hp).1) (inR (Finset.mem_filter.mp hq).1)
        (Finset.mem_filter.mp hp).2 eq)
  have hV : ∏ p ∈ V, weight p ≤ weight N ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (large p (inR (Finset.mem_filter.mp hp).1))
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ N rfl (by omega) (fun q h => large q (inR (Finset.mem_filter.mp h).1))
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one : 1 ≤ weight N := by
    have nn : (5:ℚ) ≤ N := by exact_mod_cast hN
    unfold weight
    rw [le_div_iff₀ (by linarith)]
    linarith
  have nonneg : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos)
  calc
    _ ≤ ∏ p ∈ B, weight p := paths
    _ = (∏ p ∈ V, weight p) * ∏ p ∈ M, weight p := (Finset.prod_filter_mul_prod_filter_not B (fun p => g p ≠ 1) weight).symm
    _ ≤ _ := mul_le_mul (hV.trans (pow_le_pow_right₀ one cardV)) hM nonneg (pow_nonneg (zero_le_one.trans one) _)

/-- A partition records its selected product and the reserves that were left unused. -/
def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | c :: cs => (splits cs).map (fun u => (u.1, c :: u.2)) ++
               (splits cs).map (fun u => (c*u.1, u.2))

theorem split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
    ∀ w : ℕ, w ∣ O.prod → ∃ F, (w,F) ∈ splits O
  | [], _, w, hw => by
    have h : w = 1 := Nat.dvd_one.mp hw
    exact ⟨[], by simp [splits,h]⟩
  | c :: cs, prime, w, hw => by
    have pc := prime c List.mem_cons_self
    have rest : ∀ x ∈ cs, x.Prime := fun x hx => prime x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hw
    by_cases hc : c ∣ w
    · obtain ⟨d,rfl⟩ := hc
      obtain ⟨F,hF⟩ := split_of_dvd cs rest d (Nat.dvd_of_mul_dvd_mul_left pc.pos hw)
      exact ⟨F, List.mem_append_right _ (List.mem_map.mpr ⟨(d,F),hF,rfl⟩)⟩
    · have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc).symm
      obtain ⟨F,hF⟩ := split_of_dvd cs rest w (cop.dvd_of_dvd_mul_left hw)
      exact ⟨c::F, List.mem_append_left _ (List.mem_map.mpr ⟨(w,F),hF,rfl⟩)⟩

theorem split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
    (d,F) ∈ splits O → F.Sublist O ∧ O.prod = d*F.prod
  | [], _, _, h => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | c::cs, _, _, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons_cons _, by simp only [List.prod_cons,he]; ring⟩
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons _, by simp only [List.prod_cons,he]; ring⟩

structure Feasible (R : Finset ℕ) (O : List ℕ) (N A B : ℕ) : Prop where
  primes : ∀ q ∈ R, q.Prime ∧ 3 < q
  reserves : ∀ q ∈ O, q.Prime
  distinct : O.Nodup
  free : ∀ q ∈ O, q ∉ R
  absent : ∀ q ∈ fixed, q ∉ R
  floor : ∀ q ∈ R, N ≤ q
  ledger : ∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q
  below : B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q
  near : 2^256 * A * (∏ q ∈ R,q) ≤ (2^256+1) * B * ∏ q ∈ R,(q+1)

theorem least_shape {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    have bound := two_mul_le (s.primes q hq).1 (by have := (s.primes q hq).2; omega)
      pr (by omega) hdvd
    have := least q hq
    omega)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

theorem next_state {R : Finset ℕ} {O F : List ℕ} {N A B p i d : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F) (p+1) (A*p) (B*(p+1)) := by
  obtain ⟨sub,prodF⟩ := split_resources hf
  have hsucc := Finset.mul_prod_erase R (fun q : ℕ => q+1) hp
  have hprod := Finset.mul_prod_erase R (fun q : ℕ => q) hp
  have pnot : p ∉ F := fun h => s.free p (sub.subset h) hp
  refine ⟨fun q hq => s.primes q (Finset.mem_of_mem_erase hq), ?_,
    List.nodup_cons.mpr ⟨pnot,s.distinct.sublist sub⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact (s.primes _ hp).1
    · exact s.reserves q (sub.subset h)
  · intro q hq hR
    rcases List.mem_cons.mp hq with rfl|h
    · exact (Finset.mem_erase.mp hR).1 rfl
    · exact s.free q (sub.subset h) (Finset.mem_of_mem_erase hR)
  · exact fun q hq h => s.absent q hq (Finset.mem_of_mem_erase h)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have := least q mem
    omega
  · obtain ⟨a,k,hk⟩ := s.ledger
    have dp : 0 < d := by
      by_contra! h
      have hz : d = 0 := by omega
      simp [hz] at eq
    refine ⟨a,2^i*k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^a * O.prod * (∏ q ∈ R,q) := by rw [←hprod,prodF]; simp only [List.prod_cons]; ring
      _ = _ := hk.trans (by rw [←hsucc,eq]; ring)
  · have h := s.below
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
  · have h := s.near
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
def cutoff (A B e : ℕ) := 4 + (2*e+4)*2^256*A / (A*2^256-B*(2^256+1))
def tailCheck (A B E U : ℕ) : Bool :=
  decide (5 ≤ U) && decide ((2^256+1)*B*(U+1)^(E+1) < 2^256*A*(U-1)^E*(U-3))
/-- A common-denominator Bernoulli bound for the open paths and the Mersenne tail. -/
theorem tail_loss (x : ℕ) : ∀ e : ℕ,
    (x+4)^(e+1) ≤ (x+2)^e*x + (2*e+4)*(x+4)^e
  | 0 => by simp
  | e+1 => by
    have h := Nat.mul_le_mul_right (x+4) (tail_loss x e)
    have hsmall : (x+2)^e*x ≤ (x+4)^(e+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) (by omega)
    calc
      (x+4)^(e+1+1) ≤ ((x+2)^e*x + (2*e+4)*(x+4)^e)*(x+4) := by simpa only [pow_succ (x+4) (e+1)] using h
      _ = (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*((x+2)^e*x) := by ring
      _ ≤ (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*(x+4)^(e+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsmall) _
      _ = (x+2)^(e+1)*x + (2*(e+1)+4)*(x+4)^(e+1) := by ring

theorem cutoff_valid (A B e : ℕ) (hdelta : B*(2^256+1) < A*2^256) :
    tailCheck A B e (cutoff A B e) = true := by
  let c := A*2^256
  let b := B*(2^256+1)
  let d := c-b
  let g := 2*e+4
  let x := 1+g*c/d
  have hd : 0 < d := by dsimp [d,c,b]; omega
  have hdc : d+b=c := Nat.sub_add_cancel (by exact Nat.le_of_lt hdelta)
  have hg : g*c < (x+4)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [x]; omega)
  have hs : b*(x+4) + g*c < c*(x+4) := by
    calc
      b*(x+4) + g*c < b*(x+4) + (x+4)*d := Nat.add_lt_add_left hg _
      _ = c*(x+4) := by rw [← hdc]; ring
  have hxpos : 0 < (x+4)^e := by positivity
  have hmul := Nat.mul_lt_mul_of_pos_right hs hxpos
  have hloss := Nat.mul_le_mul_left c (tail_loss x e)
  have hstrict : b*(x+4)^(e+1) + c*(g*(x+4)^e) < c*(x+4)^(e+1) := by
    convert hmul using 1 <;> ring
  have hbound : c*(x+4)^(e+1) ≤ c*((x+2)^e*x) + c*(g*(x+4)^e) := by
    simpa only [Nat.mul_add, g] using hloss
  have hh : b*(x+4)^(e+1) < c*((x+2)^e*x) :=
    Nat.lt_of_add_lt_add_right (hstrict.trans_le hbound)
  have heq : cutoff A B e = x+3 := by
    dsimp only [cutoff,x,g,c,d,b]
    rw [show (2*e+4)*2^256*A = (2*e+4)*(A*2^256) by ring]
    omega
  have hc : 0 < c := by omega
  have hdiv : 0 < g*c/d := by
    apply Nat.div_pos
    · have hg1 : 1 ≤ g := by dsimp [g]; omega
      exact (by omega : d ≤ c).trans (Nat.le_mul_of_pos_left c (by omega))
    · exact hd
  have hx2 : 2 ≤ x := by dsimp only [x]; omega
  simp only [tailCheck, heq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rw [show x+3-1=x+2 by omega, show x+3-3=x by omega, show x+3+1=x+4 by omega]
  simpa only [b,c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

theorem ratio_bound {R : Finset ℕ} {O : List ℕ} {N A B U : ℕ}
    (s : Feasible R O N A B) (hU : tailCheck A B O.length U = true) :
    ∃ p ∈ R, p < U := by
  classical
  by_contra! no
  simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at hU
  obtain ⟨h5,hn⟩ := hU
  obtain ⟨a,hled⟩ := s.ledger
  have ids : (∏ q ∈ O.toFinset,q) = O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  rw [←ids] at hled
  have primes : ∀ q ∈ R ∪ O.toFinset, q.Prime := by
    intro q hq
    exact (Finset.mem_union.mp hq).elim (fun h => (s.primes q h).1) (fun h => s.reserves q (List.mem_toFinset.mp h))
  have sep : Disjoint R O.toFinset := Finset.disjoint_left.mpr (fun q hR hF => s.free q (List.mem_toFinset.mp hF) hR)
  have tail := tailEstimate h5 no primes (fun r hr h2 => factorBudget primes sep hled hr h2)
  rw [List.toFinset_card_of_nodup s.distinct] at tail
  have product (q : ℕ) (hq : q ∈ R) : (1 + 1/(q:ℚ)) * q = (q:ℚ)+1 := by
    have pos : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have ident : (∏ q ∈ R, (1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have ppos : (0:ℚ) < ∏ q ∈ R, (q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←ident] at near
  have near' : 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ ppos
    norm_num [mul_assoc] at near ⊢
    exact near
  have contradicts : (2^256+1)*(B:ℚ)*(weight U^O.length*(((U:ℚ)+1)/((U:ℚ)-3))) < 2^256*(A:ℚ) := by
    have hu : (5:ℚ) ≤ U := by exact_mod_cast h5
    have ht := (Nat.cast_lt (α:=ℚ)).mpr hn
    push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 3 ≤ U)] at ht
    unfold weight
    rw [div_pow]
    field_simp [show (0:ℚ) < U-1 by linarith, show (0:ℚ) < U-3 by linarith]
    rw [pow_succ] at ht
    nlinarith only [ht]
  exact (not_lt_of_ge (near'.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) contradicts

theorem within {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ} (s : Feasible R O N A B)
    (hp : p ∈ R) : B / (A-B) < p := by
  have prpos : 0 < ∏ q ∈ R.erase p,q := Finset.prod_pos (fun q h => (s.primes q (Finset.mem_of_mem_erase h)).1.pos)
  have cheap : (∏ q ∈ R.erase p,q) ≤ ∏ q ∈ R.erase p,(q+1) :=
    Finset.prod_le_prod (fun q _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have large := s.below
  rw [← Finset.mul_prod_erase R (fun q : ℕ => q+1) hp, ← Finset.mul_prod_erase R (fun q : ℕ => q) hp] at large
  have step : B*(p+1) < A*p := by
    have st : B*(p+1)*(∏ q ∈ R.erase p,q) < A*p*(∏ q ∈ R.erase p,q) :=
      (Nat.mul_le_mul_left (B*(p+1)) cheap).trans_lt (by simpa only [mul_assoc] using large)
    exact Nat.lt_of_mul_lt_mul_right st
  have pos : 0 < A-B := by
    by_contra! h
    have e : A ≤ B := by omega
    nlinarith only [step,Nat.mul_le_mul_right p e]
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt]
  nlinarith only [step]

def properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)
theorem noFactor {p : ℕ} (hp : p.Prime) (f : ℕ) : properFactor p f = false := by
  cases h : properFactor p f with
  | false => rfl
  | true =>
    simp only [properFactor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with eq|eq <;> obtain ⟨low,high⟩ := h.1 <;> omega

/-- Each excluded dyadic cell carries one explicit proper factor. -/
def verifyCell (p s : ℕ) (hits : List ℕ) : Bool × ℕ :=
  (properFactor p (s%1099511627776) || decide (p ∈ hits), s/1099511627776)
theorem verifyCell_sound {p s : ℕ} {hits : List ℕ} (hp : p.Prime)
    (ok : (verifyCell p s hits).1 = true) : p ∈ hits := by
  simpa [verifyCell,noFactor hp] using ok
def verifyRow (hits : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, b, cert =>
    let cell := verifyCell (b-1) cert hits
    cell.1 && verifyRow hits k (2*b) cell.2

theorem verifyRow_sound {hits : List ℕ} : ∀ k b cert j : ℕ,
    j < k → verifyRow hits k b cert = true → (2^j*b-1).Prime → 2^j*b-1 ∈ hits
  | 0, _, _, _, h, _, _ => by omega
  | k+1, b, cert, 0, _, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    simp only [pow_zero,one_mul] at hp ⊢
    exact verifyCell_sound hp h.1
  | k+1, b, cert, j+1, small, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    have eq : 2^(j+1)*b = 2^j*(2*b) := by rw [pow_succ]; ring
    rw [eq] at hp ⊢
    exact verifyRow_sound k (2*b) _ j (by omega) h.2 hp

structure RowData where
  w : ℕ
  k : ℕ
  hits : List ℕ
  cert : ℕ
  deriving Inhabited

def knownComposite (n : ℕ) : Bool := properFactor n (Nat.gcd n 2305567963945518424753102147331756070)
namespace JumpBook
def good (n f : Nat) := decide (1<f ∧ f<n) && n%f==0
theorem excludes {n f : Nat} (h : good n f=true) : ¬n.Prime := by
  intro prime
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h.2) with v | v <;> omega
def tests (p : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,j,z => good (2*j*p-1) (z%2^48) && tests p n (j+1) (z >>> 48)
theorem certified (p : Nat) : ∀ n j z k,tests p n j z=true → j≤k → k<j+n → ¬(2*k*p-1).Prime
  | 0,j,z,k,_,lo,hi => by omega
  | n+1,j,z,k,ok,lo,hi => by
    simp only [tests,Bool.and_eq_true] at ok
    by_cases eq : k=j
    · exact eq ▸ excludes ok.1
    · exact certified p n (j+1) (z >>> 48) k ok.2 (by omega) (by omega)

inductive Tree where
  | nil
  | node (p j : Nat) (factors : Nat) (l r : Tree)
  deriving Lean.ToExpr
def Tree.ok : Tree → Bool
  | .nil => true
  | .node p j fs l r => (1≤j) && tests p (j-1) 1 fs && l.ok && r.ok
def Tree.get (p : Nat) : Tree → Nat
  | .nil => 1
  | .node q j _ l r => if p<q then l.get p else if q<p then r.get p else j
def Safe (p j : Nat) := 1≤j ∧ ∀ k, 1≤k → k<j → ¬(2*k*p-1).Prime
theorem Tree.safe (p : Nat) : ∀ t : Tree,t.ok=true → Safe p (t.get p)
  | .nil,_ => by simp [Safe,Tree.get]; omega
  | .node q j fs l r,h => by
    simp only [Tree.ok,Bool.and_eq_true,beq_iff_eq] at h
    simp only [Tree.get]
    split
    · exact l.safe p h.1.2
    split
    · exact r.safe p h.2
    have same : p=q := by omega
    subst q
    have pos : 1≤j := of_decide_eq_true h.1.1.1
    exact ⟨pos,fun k low high => certified p (j-1) 1 fs k h.1.1.2 low (by omega)⟩

structure Page where
  tree : Tree
  ok : tree.ok=true
inductive Index where
  | leaf (page : Page)
  | fork (pivot : Nat) (left right : Index)
def Index.get (p : Nat) : Index → Nat
  | .leaf pg => pg.tree.get p
  | .fork q l r => if p<q then l.get p else r.get p
theorem Index.safe (p : Nat) : ∀ t : Index,Safe p (t.get p)
  | .leaf pg => pg.tree.safe _ pg.ok
  | .fork q l r => by simp only [Index.get]; split <;> first | exact l.safe p | exact r.safe p
end JumpBook
namespace Seed
def word : ℕ → ℕ → ℕ × ℕ
  | 0, s => (0,s)
  | fuel+1, s =>
    let b := s%256
    if b<128 then (b,s/256) else
      let tail := word fuel (s/256)
      (b%128+128*tail.1,tail.2)
def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
def modLoop (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,a => a
  | k+1,e,b,a => if e==0 then a else modLoop p k (e/2) (b*b%p) (if e%2==1 then a*b%p else a)
def probable (p : ℕ) : Bool := p==1 || p==2 || p==3 || p==5 ||
  [2,3,5].all (fun a => modLoop p (p.log2+2) (p-1) a 1 == 1)
def rho (p : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0,_,_ => none
  | k+1,a,b =>
    let x := (a*a+1)%p
    let z := (b*b+1)%p
    let y := (z*z+1)%p
    let f := Nat.gcd (max x y-min x y) p
    if f≤1 then rho p k x y else if f<p ∧ f<1099511627776 then some f else none
def findHint (p : ℕ) : Option ℕ :=
  match small.find? (fun f => decide (f<p) && p%f==0) with
  | some f => some f
  | none => if probable p then some 0 else rho p 512 2 2

def frequencies : ℕ → ℕ
  | 0 => 0x10007af3d31e68f1277b3b99d84e9e71d38bdc2ee0e70037c1bbcdc66bbb58dab0d4a69b3469a04ce864a31d98c4c5b622b0f184cc0a5d62e7970cb705af2d11668b12565ab1156cab154aa9dd49aa3b4e9a72137a9a74c4a5e52ca94f48123dd1d28e046722f114c890416207900c7f03ec1ef0f387843a59d08e6471e37b1b80da46c032818f8c5461d2ff97bcbaa5bb2bd15a8ab45512a5151ca665152511284916480233112885c4141ce8e346f63781b00d5468232f1560a484dc26112188543ea1cb0a204882240f80730338158088043821810a084041820810208003f81f80fa07c03d81e80f207803b81d80ea07403981c80e207003781b80da06c03581a80d206803381980ca06403181880c206002f81780ba05c02d81680b205802b81580aa05402981480a2050027813809a04c0258128092048023811808a044021810808204001f80f807a03c01d80e807203801b80d806a03401980c806203001680b005602a01480a004e026011808804202000f807803a01c00d806803201800b805802a014007803801a00c0058028012008003801800a0040018008002000
  | 1 => 0x10007cdbe35efaf707afbd39e72f2076f3b49d8aeb9754ba69d10e7871db8c9c4ae1a704b7edbcedd36c63611aead696ab3515a60d196683311970cad64eb23d8f8c65610b061816c005f8af8979ebbb5be2dcd6cab5a5a4ace964ab13568ab19572aac550aa454f6a66514288942aa0d4fe27b93b49c64c425f92e09644aa251d26a92146b23211728ad44e22410f0865413a07101a8013f89f8cfa27bc3bd9dc8ec875a3a59ce8e5271536b1b30d7c6ad34f1a3ccf466630397e0bcc5d52de96a0b1c57328593f09d24d826092a891846a234119c8cc465232118c8c4461230117c8bc45d22e116c8b445922c115c8ac45522a114c8a4451228113c89c44d226112c894449224111c88c445222110c88444122010fc87c43d21e10ec87443921b90d886a43421990c886243021790b885a42c21590a8852428213909884a424211908884242020f107483841b20d106483041720b1054828413209104482040f207103481840b2051024810407202100c8023ff1fe8fec7f23f71f88fb47d23e41ee0f5879a3c11d70e7c71a37a1af0cf86282e615909e44701eb0c4844c124000
  | 2 => 0x10007d2be69f14f7e7b4bd5de84f2c772bb71d9eec475a3aa5d30e86725b90dc74e31710b83dbf4de86d7b695b32d8e6bd35a5aa0d3967cb3b99c2cd8665b2ed950c9562db14988cc3b616b079810bf45df2ed9750b9e5c82e0d6deb5b5942c81628b0b57eabb95b4ac7547aa154f8a7052fa94947ca284f8a7a13b69d34e2a6dd34498b4a6a51126e92a48d24311f08e54532279122884439a1850988343fc9fc4fd07dd3e71f08f5e79e3b31d74ea474639c1ca4e286fe35b9aacd3a69133e199cc9c6362ee1734b745a92c915e0ab253a29b94d8a6a53429994c8a6253029794b8a5a52c29594a8a525282939498a4a5242919488a4252028f9478a3a51c28d9468a3251828b9458a2a5142899448a225102879438a1a50c2859428a125082831414a085032811404a004ff27f13f49f84fb27d13e49f04f727b13d49e84f327913c49e04ef27613ac9d44e9274139c9cc4e527113849c04df26f13749b84db26c135c9ac4d526a134c9a44d126713349984ca26493189844be25b92c89584a524f125891247b235115487e4272040f947783881a60c105662530ed0540166000
  | _ => 0x10007ed3f05f54f917bd3d99ea2f3c7933c4de00eec76bbb11d64e9e74539d5cc4e4e71d389dc28e006f63761b86db06cf3629aeed626a6b4e9a4cd1167eb3ad9b0cc4657b271910c7462fb131870c24607afed7cebd35dfaeb1732b875ba2d8169cb395932c495faae35662ae1544a8c53b298949ca3b513a84d3fe9ea4eba71136499e4c5a5dd2c695149e24992228fc473a34517c8ab44c22110de858421a0bd0388083f89f78f947b43cf9e28eee7643a79cf0e5071437f9bacdac6c13561a5cd0666f32d191cc6461b30217c0bb05ba2db16ccb605ae2d616a8b4e5a42d0967cb3859a2cc1654b2458f2c69628b0e5852c19600afc57c2bc95d8ae65712b715acad05642b01574ab45572aa1544a9a54a2a3150ca7e53c29c14d4a6452d2951498a4451e28c9454a2250e2851418a044fe27d13d49e24ec27213809b24d226693209844bb25b12c495a4a724f126092448c24291f88f0471235118c8ba456227912087e438217109883c4152040ff47e63e81ef0f5078e3ba1d58e7471e3811b80d8069833b1930c485f82e51658ac452427212588843dc1ae0a98378002000

def freq (tab i : ℕ) := (tab >>> (13*i))%8192
def locate (tab k : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | n+1,b => let v := b+2^n; locate tab k n (if freq tab v ≤ k then v else b)
def bytes : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,out => out
  | n+1,x,a,i,out =>
    let k := x%4096
    let t := frequencies a
    let b := locate t k 8 0
    let c := freq t b
    let f := freq t (b+1)-c
    bytes n (x/4096*f+k-c) (if b==0 then 0 else if b<8 then 1 else if b<128 then 2 else 3) (i+8) (out+(b <<< i))

def seedCells (w : Nat) : Nat → Nat → Nat → List Nat → Nat × List Nat
  | 0,_,src,acc => (src,acc)
  | k+1,i,src,acc =>
    let p := (w <<< i)-1
    match findHint p with
    | some f => seedCells w k (i+1) src (if f==0 then p::acc else acc)
    | none => let (f,z) := word 12 src; seedCells w k (i+1) z (if f==0 then p::acc else acc)
def seedRows : Nat → Nat → Nat → List Nat → List Nat
  | 0,_,_,acc => acc
  | k+1,last,src,acc =>
    let (v,src) := word 32 src
    let d := v/8
    let w := if last==0 then d else last+2*d
    let (n,src) := if v%8==7 then let (u,r) := word 3 src; (u+8,r) else (v%8+1,src)
    let (z,more) := seedCells w n 1 src acc
    seedRows k w z more
def divisors (p : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,j =>
    let v := 2*j*p-1
    let g := Nat.gcd v 2305567963945518424753102147331756070
    let f := if JumpBook.good v g && g<2^48 then g else (findHint v).getD 0
    if JumpBook.good v f then f::divisors p n (j+1) else []
def tree (ps : Array Nat) : Nat → Nat → Nat → JumpBook.Tree
  | 0,_,_ => .nil
  | d+1,l,h => if h≤l then .nil else
    let m := (l+h)/2
    let p := ps[m]?.getD 0
    let fs := divisors p 31 1
    .node p (fs.length+1) (fs.foldr (fun f z => f+(z <<< 48)) 0) (tree ps d l m) (tree ps d (m+1) h)

def v0 := (bytes 673 0x15ddfb48583cd26bed12daf91e604f9b1f304cc3de028e5a48e2314bcb931da79c8ace16ba75147c0e32d05ec70053488c7dabb4f5906f88811df0ea22dbe89dac20e828862f2148b398018eba730476c7e251a2223b908706975014a2d9e5b019c56f85dd4af36b6a9e11194d2402c4cf4550dc9df8d2174a92f6d062abaa34f72ce7fc844c9176d9448b723d54ff85a4d1bd5c1fbf63a12c6f8d50e85c7e35f59bc45cf6f68dbe6e08c022482d89d0a0675812090c5eaa0161248d2e49fa39f9e4dde11f57b6dfc6a936d3ca64df66d55c285c683278b5e0178ae88384342b78812a835407a10b2c3a137578912e66cb515667a49bd4003501774757f4533a2cbbdb6e2deca97730bd3fd0384af34fb355150446b8e17d8c7bb0d80c77afc6e75804c1a5fc01f207c93f203bd53b9d8dcf97d13c0b6bffd22885be9a89a439c0385d8c5930cae2b04118f5c265d2f17cd9c431c263aea08bcb6fa5e37f6af235152f51f2c02d6d721f94be5f04ce38ec8a36513a74d5b00754676eacb5a850e64317678051967a8a0411554ff2f10cde40d399be6773b6ebfcc062ff31baa88a0de9bddc1efe1e98ea3cb0a3cf6ee20ff676a68dce590a9f675578360ce31b298be3b450a444d7bc2a38ec75700a2a86c556d53c3feeed3cb43cec762307c4f07edfaeeaf8bec6d7f3bddbf454a1801156f22a8cb989a7cdf9425c4c665b3531de2f9d98cf961fe7bf0cf3b57ecd80b5e0c4814a5334b95277b2ac08403faa2207cce0a0a84a80e855ccf42cac7c2c22e653fdd9f72e6afef99a94f506bcc76ed7aaa562a06cd16e99788cd267595d3a5a4486ffd7253cb45667a46d891f308c91c48566bacf6c434b7c72983d7d2150d7bbef24bb7ff92c7c0e5a1bed672e1ce1ecba35043c5c3b0d9f7e23e4bd4863782d39370db28f86150b4ee08b1765010 0 0 0)
def q0 : List Nat := eval% seedRows 256 0 v0 []
def v1 := (bytes 739 0x21ef5b5351ff8d001f87036ecbf8ca3cf9e3e902c133b9f97876de124abf71c55fae2654c4d6bc538c55653025080bce270002415a5e9fda136dc2cdd64246a03286af9a7119e2c2c29e021322d7b1e94728230730bfdeba4ed4058bdf899017cfb046e875b744f1185c58ad03395b072cea4e9b82b1375905ffe8a0a8c7d94d369abe2985f6eb583b0bd1973bffcecef34ba4ff9ccd8c55a817974c9c584586f194f0da0c8585652df776432adba137de5952903258251349456a34d4f7fba6cb612a1fa8cc7364df9eb702fa9af6d9d19be8053af06c71c46a31a153c69ed86f5f11ea8b1bde5a5e20689f5425eb6001fa83862bc4da193842eeba02ee1a3f591751e1b68f6d6f6e9dba0e8101b7cadd44a39cb9692a3bcf76b8766e9868c91af02f3a2df4c313b27cf8a0f630d2f40d91467373c20f3cd6f86602c4d62e0208069be79cf8328371166def7f8bd2f0fe35a1d123558a160497542b1758906a8e23932dc8433fadb9dc742a808c9d7daf39f42106b23ac20eb25c395c5114e380b847d6ba2b81575ba8766d2294749bdcd3d96badf68d16054495e6f6ff9218cf6b8b441cb0cc1751f81363d503a90beecd6cd7a4fa7ff1aa0c222b54a91824142051ff4160cea938eff9ac32e1ddc37f408fb51be6c85f3795f8d8086a4d225716f8d8b3f27168ad932a8aa3a75b2a305ec591990aebb9bcfdf0be5e60e1e3003b8b2bb369b6082489ba2fd015af299e7af47dc73cb8459c4245a26999b070da19c4d01728a17e53ac1d6f22e7a7126e1f5d38275218780cbf56ab9a5a5794e69a6e3c21b51ad762cbdd823e1bfe3991860229a00b7cc69b9b63ea19acc406e6c00f612cf5d62e129d2d563e69203e22f9151a058e7dca7f5a5778d8c53f04a65dc525b6a4a326c512cf8e601dedfa1baaa3a7affa839f6ded9 0 0 0)
def q1 : List Nat := eval% seedRows 256 0 v1 []
def v2 := (bytes 775 0xf78f44cb2a7c17c35533d72c29e01afecc98d233f1a4ef49a13a2304f2caec49450a1699975cadd9ccd92af1333c10663f9b8984b3488db42c423e77538602c861ca6845e8d10d625aeb667269925df69d8bc5c21fa8104137f3a5b5d5afc2a095a242f35fec200c48a59b01ee869465fbbcf783749d3b3cf004e1f21ccf0ea61a59fe61a989baebb4dfdd5505318bacc9bbe8fdc3f26009c8fad38ff5cd0855627ef9fd1325b43626ce2d5e606ce70e223d6e0c476238fc4ecec11e4bcfe4b53e041f92f911fe9b94e060add8a215dca07111df4c5af35c0f67354ee210fba393665d3c5ae0555dc2e0697da00ba0d857117c1e392587b2a42beef572a06beac602bec02c4dc72b32e6bc49a3b68960052a7ac358ce1fb970083d7dafc274e2bfbe78145e0e90e66f013d65f3a1dd586b2bff343ce8b9365a6dca6a7bc68263aa7b1322ccf68b01a1166809844ed7212145fab6c5d2492919bb5c97aa04451252262c3ccd26b1564b4826525c3b4f95462889bad54090a9372ec6b3fdc372a989d57b20a835bb78c8194e342aacdd86b2b1c11863dcaa94bbfdd858ba23addbd722662b430a302ee402c7df90a41a178b902abc3d2457f5676f097dc6ccf1f9bd1c4b337c9e414e305ef1af4f5b91a08b9612da41ded46fe219202015200eb53ecce038fe0d49ae9552a3d7b8c16d987e9a3cadff25387d66476a53dfd2c70c80a8699d9027846ec9a849bdce609dea4416bc091bc7b94347fc799d1899eba575f1a257732687cd94b4701e03857a627564dee1f2fa5722d7cdbb6aac0bbbf9d03b68aad840323581374008f9de6cab4f69ffc0168fec957298ca91bb998677d200579cc1148d5cfd95e28cac764d050fded2fa1b6e69780ae412501f69fc4ffa5485e50249b82cdd3f2192152ab4dce9eed0a54a4f37409c5d46e98076a654efdc1e61a4d72a4396695d898b8900e3630a 0 0 0)
def q2 : List Nat := eval% seedRows 256 0 v2 []
def v3 := (bytes 795 0xaab3fca43439d78787e7305e118c4fbe0b4ceab789adaf5fbafc0dee86a626d8779d7aef64c334406e97937839e0f69dc903caceacfb13900e174234615c4c9387442c4c1c7f99f5c9f3e0bb3e0c39933f188a0473a59e7e769bbd07e67e3e6b0f9c763b7e9d8f84629755472caeb05f48e2ae2989e7dc86146d88d650e621059dd4c4b0b267a5d637242c71dd1258ee433023afff2bd6f583b6084a3881bc28f96e288c8b6d404e7bf7a31b5b0ce403402534ecf1039bcf1bcc429abdb902ee780e4c3fdca3252e2cb2c9533f5f5118c001c4bab82c8a91ccb48aadf2f810f1dc56ae126bdc387d6c15d16e6971ddfa15518e56df6f581dd35aad4be25ccb8ccedff6639df1114d9f462fce89ba3074a07295cd52cc51d4cc1aa9d5375e802789f8ffc3865617077ae3ea08a2497094dbee345212213455a2c00f8956b97434c95a674a6584b5a213e42c2082add33c957a97de6c1c5765b1064c3af74dfba9b381eceb3ba0f01b843c9c54e66852e1d5f7b66d0c13ef59fa5be6167797585f2d5a0ec4c0fae8f2ad231864df273800d4d65685d2b55a1c2d38424b3692041199dcfcbee249ec32d146d2228033c8aaf4a851b276bec4340566bcfa5f372299566a30d7bcda3e42dffa0d8aa6b9c44a1777a28051b710c16b00baff44f357192e6f985bd22690ff14f165573e717ebc01c0df7a25da76a9ee1e5088a3fc7e5fa3f892d97c59b2bbe059e02c4f51a803220389b393264695bfbbab84e1d63fc0121e2f216b7bcfd1d2b1355e87263cd5be9c7ad726ddfe79b6a06b5922222ed84eeb28b398c1584592cb2c2acb80a5fa55504dcf486c699bcd4ddf790dd1a85a41e86bc29c81dfe6233c3ce106b1e0f831b070e1e702cc236c53c4750b80604d5413900c28d3708f5a90f734bcb311a140da0df3370c91bef17072c3ccea5421bf9c908644830aba33fc9892677eb5a20f0bf7e8421272f5ab4ae 0 0 0)
def q3 : List Nat := eval% seedRows 256 0 v3 []
def v4 := (bytes 787 0x6118e10aee2174111a5c9c6016f2b1683ad564e2ceb22486ded98bff57da418dafe3a31546dd37686f27e930a61130f15de3c93453923451118a44721eee6b3a4ac4a9e007270453dc51454efa848fea72a6fd8c39fe72895a6f6a1c7d06f090ae35715fba8babb701edcdc08b6c391de5feb3c223569e33ade682cb6e5c2962442afafe8e3b9eee1c5b87888ad6130dcbe59206174b91ab8bb7f0c081738286b847c6e398bfaa132e0a51a36ad6f4adeceaac43860edc3a105153ea404614f3c6965c3f2191f2616fc3a9daa154b13efb47d846b17307f97b19780d7c12f75ba1fbce3e8ddb2503c459460b9e721752d20d8907be9cbd2a9e9b5ab38bbd6b3ff6818c7dfbf172c6a5b6fafee11a95bf098f8442d9f31708a65428e847ab23b786ad6735ca606180cabeb26d55d1d043ec0c7db0783225eb7a46aef09cbc7f9197b65902b6d44ffdc2cc30c6d356c6a5cc29b67d07b3376d47bfbf53900f4d72268e17b08bb6e2ec8bb4b65a2adfb48cef709f064dc61744d5fd7324ce1b5b21b129f41c3d88f3bcf18bf91cda942137e7d4db4d0290e8b5fec56b426137bec6cd0ea42774b31d3ba53de1ae102dfa6c29a1a0be6251537dd5e12873f7809bdf209f4699dafd29af85b3ea25d6ee548e76c44d96cbc582dcf7c50d2643a5dbf6a550347fe9c908edb1600ca21e9428cf3405368821920c69c926dcb36f2b8f7c9b72ee8ba27089521ae8561d5d00ac2bcfa2df39367547fe6fc321e2a92cfec38042670f154057ad48f76699cae0dc57a033b999d514ad4b22e53d5d4c50179ab181cce33f382723cf89ef54b42d0088dc131821dc447a25fb39fb17a4cd8b08f2f44f05ae4a5828507b23cb0e19bd25f03e6d72c4563928105294e545ac82676ee34c8cac078199f848142ff51d3d84f7f6d2a556e9cee12f0e8e4fee28c1182dbf5817bdb797dcc7b41d29d887747964cf7641bea88622 0 0 0)
def q4 : List Nat := eval% seedRows 256 0 v4 []
def v5 := (bytes 799 0x193c11c1c91d39d177ebbde3ce57990eaa522f1976b26f066beed8cee87b7a1cf81a1a7007a939385d6b0e14c847fdc4b636e97457435c360b227a91ae68e1ff95346a761c2af0571022f6718d34a66ccf08613970987a35035d1f6f4f510146e78008212598ffc864558d56e369f05fef283670e616c189e8aade27b9885d3e51853613e8f03b94383dbe9f3f568d25bf0dbbb514bca8e27f482c38cc37aaafa18cf4f2b31a954e36e7db9b7645bd4b4fac10f9d8a0619c83c5e9995a5b96ce125e2825e54acee1f7f85b2a1b426a5dea7f826d25d322edee22d48921ba97dce07371203f6b3e88b89d021180ed0057eb37dff114fe76d09506aac43cd03116c6d43b9df56c82bfc93111830730a5d6e6e66f75dd96a7fe96989ba5213ccf1d7d54444815e1790aae7518766447c188be47451d5b499a64ee0d78b38eac5a972316044fa212a1f54a61bd15b9ee52ad2a73fc212a6f4aba2865ff8d2a0496f74eb5e7a0716fea5cf20c37792753fce4d8d509f7479d89a1c4d0e9f9574f9d220dfe9890d6affec76f1064c5d2134f42a7d860c2224cfee04cfe9a728ca15364c3880e216269f99983d25680173b5a80361f59f4bf8b05603fd0266f6cf207e8b1bc8475c465fee76a10c4b2c4eec7980dca40acfc2e36d01692d4e1de00e51bc3b921b017200ccd28455f24a908d77c98868c0cb2fabc97ea1e6a4213a8074c1a26200ccc62d538af97ecddcb54c7612d3ba22e7cffff8ff23652d1f17f07c64d79723c1ae4c2ed095b6c76ee08d0dd7033d38a48145aa5137d82f90b5a2773befd8e78d30276834a40d271ec95e301b1f309cca3a810f656809d14c7ab5207197ce8b70ad5f361271f0ef5ceb3ae42527d4f6c05c57c09864e793fa5858c6b531b7848689eabbeb1cb2fb4e4ab3a5a377b31e748d60e2ed2d1435481aa3bee8781e6ab1e04857f82b4394b3c0cc2ce056010d804c33813f8a6de266db77a97f16 0 0 0)
def q5 : List Nat := eval% seedRows 256 0 v5 []
def v6 := (bytes 839 0x2eeac3354579f477ef3b4d711cca2fcf85751a00a529f0441278224e91c1318f955f0b6acdbca689fff3999a190c74a236dde2c39c82893ed0f8608060d7b37728fdb98ab2cac49ce5939c90e2e8c684f7f561a275b5641f5bdb78fbb0acffb70a2af54e3c8fd5e70a902baa2f426c1006c795d2bd21b20193677f481190d22a1b8769873806917be02b260043a1af807a3e9fc7e43bc98a80f2aeab1a5f9dfe9934ad62758879a15fcfa8760d37576d94faea4c7d5d43fcd3153fa1c45a1dd164e2a15ded58effeb667b8d6e1aaac8f8f9e6b550c94647d6783c1c0e6ed55ec95eb4e5baa40a2eb2d7d7ca069986f7e8b4a89d496e43dd8be818cb56e3291cd4e222e965f6e9a96e7929b8975c72fc048ad4bdb6e971608666d361d6388e912d9952acb0b63f065df32fa26bd08377d6ec7f72a54fb5f092a732283ac98915e84133a4637d622a1e3dec48c8004cea38cefc96faca92b573d73154e91fdf914c7301255a958614aa01da743f4567b69dfbc156cd75e945ec18914e94b72a42554f3c072392c29b781fdea5cb05ca3e3a04ad4ae6d87c32fe8c98ff75d6a5d109271ec4f4bf19019de54b627bb0cb8bd115e9ae79710723f42615766cf39244f5916d3741a542650f84a3b9ca81d0157fc7d1397064628a239c4f9c18fd70448b309f255553427eb11ecfdee2397a02a2495077ca408001d7cc3b7fb802fa8836ad9171810faed88f1cf293cfbbfa1b5ca5c2244a4a5897f280107d79570aac80ce2b3bb841b3749831ec7ba0b40922ea196c38c260010475b58006c300fba4746d214cee55c1bb21b49423eca8dceeb3fc41a6f041defec0a1d58dbbf37aa8009cc205b1c8682b86d69d65ca023c8efbe5b3dfc64e3b11700f226013b7718c44353979025670305c51412df6df335571e884533d59480e22f0ea8b640bc2090c87dbfe134bd1943059d1521cfe8d2be18d01575338b3f56fb5834c1bcf3c4a9c1e261e513393d6cbde6cf7385ea7f0934435f64 0 0 0)
def q6 : List Nat := eval% seedRows 256 0 v6 []
def v7 := (bytes 817 0x4f93a5bb88d4172fc31ecc4d904edc2c93316897bfdc970c3f1071f37427b3defe6c0177567809f8a51b9a1d61539e12635e5d454fd93fc7efdce395889c6c6efae21719f0803f35f80edab42255cb8e847850f3eec0da83bbacbac58f1891567b15235b854f5b667bbba4372c60f1a35fc5bf8a5f39f7d809c055f6b49eca2c1b0f16b4efab31eb9b0e9b14cc46170c55f551f2d123a5f0eb54a05737f8c8bd9551ee96be1cc7d1773a82fc09db7982d7d95757fc503c0106560afeff1c7a4d1dd8ae928c34453e84ba10afbbad65446ca0f8066176f4a5571b016f4c6b119b766da4c8be6f07012f4b5dbc242abcc484316cf1303bcf95b37003b9d79be30f024b383b9d44dc44a559cdb6d0974440d4bd760f40ac9f63e195c472e4bc58dc71421b446829e887a93f59435ea2bba637482c3e93c6fa6a88108dbb1354f4f313f994b271b740c3631df9e5b2691f0e937ff7ada919d00db47efdc1279d733da6b6c972dece8ad0f629559534798e74623a87f549d003d916d65553c7005dd278a94bede752521cce85c9eaaf1e1845d6a8ea951b41086471363d745924100a71e5427f336ef62d720309102e1f601f122588e482e6fa20158e0efb83340a33e5b729ee04a9bb5b4a3d45244969cfdffd18804859bf853f64e04c88029fe1dcc83067a2fafefc59ae865f624bacdec5a4acf6c2713ea96351443913c6fdebb01fa9360319c72324b814dcfb8e2f17d7eab323b9ff4104a4002fa0fb39877c24cbd8ec91f950c086be65fdbfb8bd073e518c1e29eedb6ebbc6f202197ef69a3450ffdac565ab449c0deb45940431a7e5330a07bc968f70569d20b2218a5240bd395ce9c07d4b601e9d0ed84f99d5f22c20451f29ec6939333b8a80d85707d0b090f272d48abaf926c3ddf0ee4e3935a4a6b808b0bce6cbdeb2174e5e904f856d42f9c0c17aa4cfdbcd28bee7e0c23129c6ae91b97fd61baed2b3effee4d0262aea32ee 0 0 0)
def q7 : List Nat := eval% seedRows 256 0 v7 []
def v8 := (bytes 836 0x8b0e4879e06010ccde9697cd322fa843620f4eceb6e76aaacc6b80d7d36c973dd312d79de03ee59ac1d3d27c35ff7a848c8b7a766532d1a83d3280b1a56cb2f1c3347afb6deec7b913c2d1b25f032e9b489faea393f2ea76e851e82134d238031051dacae9c67ee25f2911690605abf1b8e014f27b5190727225883e36611b50202a8861b9b33afbf2be7579f9d6ee402cb01d6079e862c2623452b772d1e8b2a8032eb4f233a5c57c918ae4a9f286046030cf2038fa46d6790f1a704a52f3e920309d46be28ed2ee3ea5055f64ac4b5f477b5e102cac8735585bb750f40c3953466ca8984a8683a1b5e755ce99b3f851aa0750ec7336f15c91c319e055456fb24dad3bf370db8b7f79c1ea30d8352eb9e2660663db97ea9487e4fe2e11c49400886b8eb5c9fc94077c9a618d389e1d857d818b503c6b2b01a9370f563ef0816880716d5a028116a5ebf36ca6d9f431beba5809b08f98b874a773f7a1be2d27b05f5aeec8d647f812191f20e50f1fd5b3cc1153f312374624666615175cfc9f0517922c77fc0edd7157e7ca2afd13ba425a34f1ddf2e2b9720af7d21679c13663b558a6a25f12aff70d49fdac94f1cd4fcbe124f077e4f2cb19d12bd8ccc1122cff463086db992d18443152c98a960d2e8e75e9cbcd0bbee3c7c68d9515ff418fded404505ac40dc15b0cd1bf8e631156c8eeb5e62d7749dfe5cd029da230e2ca8b047eb6c0a46cd50ba310f3683742bc5188a35ee668541c9741eab26dce9aa0610c8f8d997761a7972971bb5be213e8abe2e66979f8e37d413496195f6fc775b5c46387eed1eea80e77d917abda742a6ee01e548229f8cf22e75a5ecf9be1cc6ed38337b9153182ec026442409143efdae1990233f9ee3835969a088059701cffa0476ba457f6103126c776ca7b009c7f780c64b7d9c8160862d876d83699ec76a1f31f45f4050ac5bc4a004274cd52dfb0a8e5a0256bf4815aa8dca148e51eaa52a953dbf08e686f5cf02ede9059ca8582fc0d2dff5 0 0 0)
def q8 : List Nat := eval% seedRows 256 0 v8 []
def v9 := (bytes 854 0x2c4e427525222a93957438a8c5532a02ab59abd9bff6b9b100c7a8a72c4f1dfad632552cff6e8f80cbb5b55763f59af32f771b7432a5bba29e02d3f274d56b4674d69d7b4a8957a190e033f9b3dd9d2cff43f3a70357eed3e1e64834669a644439d12dec0045d207a1622ffd29dfc3868d43d89e51ba0e1d0beb317d3b910be0444ddbccda018751f61e8a5a6984376a13929609ab7c51f8c5684527864bf390b12ef3fd74e0689d760f865f8c67b7734bab23728748d92f3a13a8d72f4868c7affb90e6cfc23e3f4546d3320fce7d0d3115a59e329b543a4476967a042e67435c4a85e93d08c35b6c1d268689d504ba158b19ad74db86ae3a7d08329537755b7671e7be7cc3160283b7c7161f157e812ababb9882ff96cbe55a3808d24890744db6d308142918f38844dde2e279f874e31b28759cce8dc95e50f8393ef1cf779334e3b9b6eb5162764519c7140a304d136efd2f82eb9323adc85699b36f0aa181bece2a3dc29a387cbf4191d791058a76d3d1077ad13b8af408f2d176fd5ad87e3ce1e8995edc1e3a32eaa4c41e4d57a8e4e1054299b0cdac1541e010bb03b0d500e21306b02179fd4d19658d09f9c7a64940142afa492cd6b4906ccee88d270924ec1a1cf3ebeacece4752a0ed595c5f7f902bab6ffbf4761a168cf52d76e4b31e6e4c56c709d8c5f4b1243fb590161fd6ffabceeda2bf4c914b310f0b161215bb5cdbcc5d55f266ed19ae9f52d09f140ff24f2b7ee5a3f6b4d0df0c925cafb0020bbfea1ca34b74a427099e00db5d49d726e6ca2327dea9ea02409a1fad159ad0d688099cf1cdc9f1b0077a8f11e7262fc888f0efa9580c1d115c4e03c30ec129b839980499cf2b2f78076cf2672312cf7948de55b5755c5a499ba867b8c05d4b4bb4e2f379beff732a304928a144d05e5b7ebbaa8ebd0e1aca3b2d439ebd03ff72c5f2d02461b2dc584aeb21b73c8c5f4e61727a7a2ce0ab3fe0fef86bb1ac818e6d6de5afbf7298a4338faddb7391939d1391f58e4b444f052ef83c242 0 0 0)
def q9 : List Nat := eval% seedRows 256 0 v9 []
def v10 := (bytes 874 0x599fc92d6f0552bb87768157b1b38ceeb678f9a351f8c432faefd867f5f44b28869526b41b4bf04c0ea9ffa0bb0d2b2784eb18173962e9df5b712032a252d881d6f8f0b552071247978bde9bd6e564195364258eca353cd9a54ee2e73c6bd8c0a5276c96512d5fa27d5dd5bde787158422abc13696523392ab832a8b0372fe57923d1b4b84855686e5987eb276c6354ad1bbda79ae45da0c8f9280a34b496dc54ba7c864c652f0bcf812ffb2db1519a716c0f3355beaa51719a972eac808cafa963b95d3c09b1ee92e12187f332892d9c7fc3ac64226f9af761a6947bf3d5d2d48f3fe226e4cf08d2bc3b1d269982a0b55ca08d648513ec2a032949ff80ffab3f82f622cde546f582faac5ae935bfca75569321cee1c2b3f6ed89bb372e3d253b7a92e4141a833fa43bfa28f7464334f16041e497c5ec4015dcbb8916d179b611728f2e9d04d3ba2a86ec8ee3618a88ad9a4411ed8e97cdfc3b0fd70ad8b9c44e3248bb21ec7922f0870718ca3b8c81f87ec263a71dfe20c1650162af3b1aa329c2c619561c934dacf1947cf7c3d937d95c8b7ceaccd08663d326c5919ee64845b3a6054a8c9068fe8891e5ebb9d7baa770db880b182346fe4fe2c4afba17a7e021d2231875aaee40721f318ee175b79f7a670177eb463376b67abbe2b5e927bb9ec8c26fd6bc0d81448e3899fdd576a9a04412d3733037904f99c05b53c40a11ef71c7e53fb7536dc3e0a5175614d7ec53fdf0466152c1d29bd6988138d3a026420b9816f926662f8293a255fef89aeb841ee76baddb44031974696d03c7b27cdb18bb9f17916330aed6b8bfaef866c9ef8b5530baf603e07cbcf449a6e41eb638424e2f954d80a6c004a6f0d3f102636e2319390a05cc797914b7312edc29242b6131bd4990b09196bf8a760d7af8519c77cc3d5dc837e1fbb6777e87a810e5ec3b504af0008017d13fa692e5b068c3fbda9ead5885650699f089a97eef910b31e657e91eb485e0ba3504fcda7a0345b730c224eee0922773a120e71816ae3093629d3f143761a42179345388d98168a873 0 0 0)
def q10 : List Nat := eval% seedRows 256 0 v10 []
def v11 := (bytes 847 0x479a69fe89977295fa8e453552121ea1c4e3501f0ec727a6a4467e438b5fbf90d9cee5c3ad7f41eb8475a0d2b2d7a04fb09b560e2ab3acdc0efb3315f7c4c6c144fc326b8bfca2da6cee2cc5f95556a4feb5c0e68a7eb6fb17a30ccdd4735e2b50a6685ef4fdf7b8741ef5eb0ee85be5343087f51b24901202024ba3357c4888f1efcf2cdac269acac55859979ad485cf4dc938a228661b909bf7fcdd14c5b117123f05c80d6fb3d0233084d8e7b0b5443f3b9f2f007071adc84e546cd8a1236dd0255bf45b554d3f87f1c309f7e99658cd6ad05b54d6eb1991d14a62dcae5d8509f961fd42a1aefe4324422d8eeb1d31d0579177234d4eb1cf85e0c6bfc708fc6b79871f7272f0f7f78cdba50217ccbc4e3512bd4b4a7abf95fab2a8c0253030dd1f1aa88761418407dc17fa72b6125309de4118d957462ec717a99c70ea02052d194f24f84e3c0a3f653e87fbc5c45b3e9006155346d034f7db5976b082b7d91a3d1f41628b89becea59aa7a0a46777bd0df833a146b71ed6b9ee81867a743d800a8b676a2d859fd882498c3d31e986233d110ea8729b6fd42fe8099f6892cc0473db6580c49c310c4ea92d38a58d8847cf8d42999da83aa08dd39acbbd006524ca5dd835594df34fe51a6a39db8beb4a943a7c5c8aaf0ee35b297f1c2264b4b7b0faac916e2c220361ada91bd0c0a1bdfc175f3b4a6688b00c032e03add53f5af8448c9fd48fdbbdee327cd276a0c9318c0d21c77461a761fc005ad64863a46681a1fca5ae21881e8543312725b19894c5750cf3f7c894b16f994e5251591d19c52a7e3d81886ba278a6bc54135cd8a7347c1b9fb2c90496fcbb791d9da4f1ab07e41ba1aac346725707a8032899b922f8b89c50d8636def578fa045bd667d3931eba8069dbcd00303e6264caeb831fe5042f820df9a35e1115e2ceab120cfda5ca16b6fc20810212a48e1b27e9ae0d2ac6ad35c15f5442f3ad07c9494c2da36a006955503292920dd835c85eaa00cf0b8d22139b3122f5b88c63b14fe 0 0 0)
def q11 : List Nat := eval% seedRows 256 0 v11 []
def v12 := (bytes 854 0x2d7564f802f6a65431e1550abbaea4d4126ab12e797e1bfc0a72366019bce9aabdf1d2838746fee31daf6fa062dfc353bcfc4359f585bdc7356d5ba03e176e116146cc65e71ff2d03bcdc04a931cdcfa96fe15c473e802c204078e10acb34093eccb9db7198a03e22fcfebbded1581275f588daf44102566ae84dced98d89e07e40d1da8a47c8cdf6d9085eaa7a573b8d1274c6c3b8e3b826975148f1eb1d59825913bec0c173b30c55fa4f39d19a045183e533a166899b6c297b72c152d8c9d5bd94805542acc12f4f0f6d98a16d1a89aaef7990fc40b7458f7f1e1caec5a6c98ced85274fb5366a97c632ca16650d68ac163c063ade2092288fc303c83269ef7ebfdd6552c457a821d23737e7baa62d74f4c5f074a6a4f6c136be1727511253ecfff73febec3b5b0e7ff1f5bb161c54a373e9b75b54201b79b55394a86f0ccf14303d651c9679f01076c2e8d782589d5daeee1f846c773d4eeb928713cb6cb2d8fa60568fe4dbbf987dc253ff2dfb2bf58dbee49073fd8209c53fc6f95748ae7e82224904fa8efacec728e9e79462272acaec1f6e7035b8074742bb8c2bf66caea8bbb0826a192655bcf9612b00c97163a9185dcd7eaf0e48172d6544e415671b8917d34d5e4fffdb39d81aeffa50d913e11b412d37265be4766aaa2ed62b69df36c1480b20cfc75f2395133033da4fcb9a5135a69ce08f22d8bdc45f494ec7d3e6e6458db2e81f1f6bedc65f5d3d69f30303b7ce015d947cbb1e9ec703446bb8a5ab7c8852c6dda14ec746b473ef5bc5c63b04bdf15885393e11d5c83f950482304ff7fbbea7a9fd3cdec2c4527b756ce605b72b31d0cd0b0fec5259165a9bfe1f303a8ebe587be29e796ced0a4237acbc297d7cb90c49712b8b7efce8134f989cd2b261a3992e83d7ed8a0920e61d78525152b30c75ea8123f4f8b61f37db24cc585bd7d95ae587c53c0ac9bb0c150fc4351490c0f74925b80564362436b3c747a9a23faf79a34dce6a441071090c89136da3805f1ce1e9feaa697c8e585e4e248d8683 0 0 0)
def q12 : List Nat := eval% seedRows 256 0 v12 []
def v13 := (bytes 862 0x2948f1850a57cb9efe953402a8f72f760eaab407d590ebf6c720222ee0d79e1ae4da308a96df83341ad704f8546cad5bfca8a9edd012375168c503686682198d47691275679725c1957e99ae7ef927bfed1562bf03c07e9dba9bff8bdf78d8379bbd0ac9baab77968aec0a19cc6cebc9aee3ed8e873a03124afb2964ef19bbc2b90d9c531e9394815e42c06bf4653639d62b7e38942c6db771e01827ca1a5a71eea97ee980118b60e22cf47b92f7dd53d0c6debf71f4919d7852aa8f74e72862eef918ec3f90f32c531d537334933783317a817931f965c4ce658cce1a75c454ab51c4cfb02dc91659ddb96a08eddfafbeafcc7fcae667849c275dbf4f63fbc2239736ba4148b3dfd17cac62822c5f893ec796c3cb1044a67e4bf53e49dec12345489955dd10dd9c0e0749755599a5c1aaa324cf1036da63f448e96c43b823d803add7aad27c883e689d49294daaa0e183195e54ab8bd4e680525330ec062d6c38cff4f6acb0d9e37f2266487dac2241fa49b572754d7c34814c836c4a669c1a5b7a8b98a6601010abfa69684de876c1a4cc00ce4c9826981785dd3c98408ea263a36b7b5ee92f33f7d9918d712f5c061d5242bfe287d1b57c02b7b3c0f389edaf9b652780c7525797d335358ac7854629ed3b5249a2245b3ccd57d8db91a1de67d8d2e00773ccfb1c265c76ed64dd26d5be271bf6c14131962f5603a7834348e07606856e2c60cdd02f181b64bc2766553687286cce0c13d6c2dc52f6ab45519c178cbe02465569510ddb225eb3b4c5cc38ba3d137c2ca334ca6c06bb0e8e381b1e33c3a166eba81075d8fb7a18544e246746e4713b78d7d15964b9b5a5d5e2e83e067e190434e992855d3961aac53201e64d377648c704a2d0b25b468bc7b9aeff203f63f01937eabffe1b533f3a20f5bd00789088611efdc728fbe4ccfc67cd866f0e0126eaaf6b444286f8d6d56a00d0b0844d26e1da13f78aec45a4ef2ca10d7f9ef4cd4e9d1b1bf219a03424ec5047e051759d7b3ef5494f33fe077f05 0 0 0)
def q13 : List Nat := eval% seedRows 256 0 v13 []
def v14 := (bytes 912 0x8043a340e809f39a5aea8a11116e9a00875d4b2a41e77cb3339968ae1fdd74efa7f5a64c354b9a25203b9571790070a69c4292b0f2a793e63fceaa4a685fb384cf497f72670110a74bcbc834f4563aecb36b53d042bbb9658bddb1127ee906034285f52dad7aebfd32a1945ec181cfbdbc4079855fe2e31887205d91849ec3a2de2be9a34760ca40922684b9d079bf7a40bb964311d7ccfcc093336767fcc323978716edbf0692a5672bcbc23a56e6d0d225cae4c651cfe3a55d56f31d036367d813ac1b3722b9373c549b581e054ff4fb2505179de9eaccccc38d27cf1ae83e20502ab8212e7a40d886bdf2cde9fe2bcc7d9d48a1ae4d0363fff44a13dc4f5959f47a3875daa1c70b57fa9d1cf9818d24acbbbf91b7c48eb631e637269f6275464fd7ee63ac912ddce0e8d7661d9eb437aecd061bdb38b4a6ad3a6cf2c508c6b6ba81ff37529012379239499fc06df11265c2ce544297603ae883e200c0abc6b36e1353493f64ff099f93a67f98ee0dcb4df3deff758c6d6a51c3d872e3041db2031afa3605488653a22a54bf19fc72bf8de5f46cdcbace2e8ed5ec39b5bf85bb2a8f48d5133a01ff15b2c5940498c6f25364abf70f522aef3aa7d59b726b61cd3250c7cb2b0fdb722dc0fb262c6c33caec90fe0b3a5f9d53581355a8eb893a5d41fe9607f499db1c2906770037ed1253ea86d5b74a8b3e8ee9232cd5e9b6221614c6e3e6ee463b2165abbb0e2e291dad700bbc850151da5eb7681aa2e9799aace3ca92f78cd17b9008c01e03a0b4b4f18ce907cde2afd04e2c30115c06df7ba9d0dffac0b09aab147bfc7a7fdb8106cbc2adb06acb526c7c14b4caddf0bba52cbf54c27da7061384810f856cee0ad7a4941765c89f19966e8bd3cbcf00dfee9dc454d6afb06048af53267b53ca33de3ba1c8ed547ed201e54bbc5ca6123f7782b91ed896eeb5bf19ad21141816a7dd5691f5b8fbc85f17bdb69824e65be69b501344d4c768fb2f8df8cc3e673a9f16863f86dded75d733ec38492a796586f4db552b16da8181841e52714c37fc535abff13a9e1038bbcd0ffdbff473e6c03ec43b542811dd8c15f4303d808b887dcce2186a2db965c93de564caf13cb9f2309 0 0 0)
def q14 : List Nat := eval% seedRows 256 0 v14 []
def v15 := (bytes 904 0x196faf533fc6cfd3f4156bdf3bf606f13e7b2647000102a07b30f040d597d72739865f07f88a08ccaadae6e69e466ca74927198262856fce729077ca880d59516bcf7608afc6f2a597a3467c264a8bc76214bdf9a73699699264fa3f6c3e6f67c744778eb4afc92e13b681f3c5c15fccf16e96184d09eae1addaf8f79adba58146bcfd100d4b235181d5569c4f34cd2e44f803ce77471b64bd976466ef2aa52dfd546447b902a12f8ca72a42e97c61da4e4930284ff11d94cb0b164d7a1a68ea15de91139f8c0adbe02534375a9223ab5675ae8ec888e57418c9cbd95e7683d048510181963e19e2b2c6a9c1a81676b63653250291f16ae2597617c86241aab4efb5d6783720a5ec5e534c1f5d8b5e8d91970e4e5de56e8dac6d4c41b27bb1cf5aac05edb16442ceca706a962410c0c21f1791de35930c12788a751c7930796428eedc7578233c0b9c44fd124ca2e59176f6431608d640a91a5402643cb2784afd315bbac8aad2d7c20f3537955412448b5f72ab796c4385405c272d90dc2f8487169e89e58b552fac43aca70219471b6ecf342bad7ac58d4542d2eebb6c221945b3da9145107cab7b5395b99454f56ca7e8a03ce8f115675bd2f523a24d5ad7f7920c8ac0979fd265395b9a486525ba2b987fba402c9db4fcc4b50614d450e3961e608f52c70e43a608f47da7ad9f73d59a539c47eabb9e050b2c5ffb9f78505954a2bf7afa761ba265e17121b8e460b8d59abb68703d328b7ce5d8098a295b0cff539e1ec85944488f6fd68436fed9350011ea8c2c53c030c99c326fe58bf711de9da29e8752cab086eebee3f2d73be3476405610c13a807fd323a494a459d9430d53a85505197fe44484c14baa98ffa362227d26837dca3e6b25690b1cd283b92a0e272c36d8d2dbd21e6169ab903fc9457dd54a34015abe93fb6b937f4f59261a6ff7c43342df0c1a4ca96741466cdcb0a3e3a339850bcc38e62e58fe4bf84c198dd83635cac28bde02fbd4bfad882dd318e9660cab204fe1c6fead9d10308eae135ae75885e9b4cdb2eee02dcd61cc3845c1a81f56f667d6cbc0baadd6046eb393c985f60e576589c3c2519c4487c2d7b4440 0 0 0)
def q15 : List Nat := eval% seedRows 256 0 v15 []
def v16 := (bytes 909 0x27a693e3ecfd2b90d52db2cfdc567d32063df30b4eadf1b54c3c9dfd02bccd713b2519d3b415593d95dce0bde20ba167559418457ec0c668083d6962ab04acc4b48bdfd64bc59a6feec4dd94b1ac5fe3023cd3702fdff9121db56540196b4a1ea7cb34f5747b376c351fc96e47cd953bde26d97e87b92935bf0c63761bf4f24b12c6c36ae0b5f43de944c01302c176d97113a1cfd41d6977449e197a13fc3675fad8d4ad95eec7cb87d8f8192329ce7dfd8e69d11df48cb1b60c85f073f2175f7966a56c7ed1d222b9fb1e8523d5c018038df63d5885b4c5c514b75f62782fe69dda9ab4280f5c26caa446b4dbd8f482e409202ebee2a56e77db4bcf358ec32589a2b70c9846d24962d01731a34bf8d0c007bbf5b1da3bcac03a9cd72b7726ef1930fb67b448049538efa12b8524b9e4b041934678bbcd8ca4493ce7203c6b852b4f97a09271ed68c1616f34be4d3a173e86e586d37f0b680ed81c03a36100e1c43cadc82c2c23cf9c9740c1137cfa3090b2d62dd6eee67e5588f0db267bdfb99db8735d27bf175be253474518ecc984fe76ee7101d2dbfa83b3409375a746277239ae9eede9fc0ee517933fa47e777c2297c46621064ad295bff342d6c5b4bbd69049cabf97e85dc0f853652d8897a38aa8ff9b5e6e970606b2a2f98b6ede0ad648e5be5d458a824ceee963fb45d23b1d2808173cde97ca04c1604a6cf91a4d624a75a85f0d85130e67d769a6ed6e1d8db7363dd923ea9ac1d148cbc989bdbf8cd7104a5083cb88d591b1b7e282be4fda145d67ce3ce328c46a7277e713c9e2b22514d3551d13ee4754bbb03db4fff26b30e78cfa151cc47a343097c27e3a96db33450c625b145e1112101761c5eb9bd4f6898b99cce9cb54587fb3b2a1d4b8ceef748d3d4209e85a9f693c1a0264012aa2ed5000e8bee50dc695824c5bee35dc5e4be9c841756cdaeda3230573f00c03bb1de49c549958a9312fe8cf0a33628d7dbd3b71d5274b04c9c1fd1c800bb88f2b1f7ca5a6d941fcf6afa80ae47a641688d9ceffc80644f4da3f02bb417075cb94faf9f08a7890dcfe1a819dec40348cf6be9976d87 0 0 0)
def q16 : List Nat := eval% seedRows 256 0 v16 []
def v17 := (bytes 910 0x132aa84679ef39d7bb6c1564c504a001fc45b5eb1f8f4c1ff96d4e1c7a6d0129115c2194fc0d91fb96ac1a7c17c567a2339ae64f55d6bcafadf06748cc33c3f12084128821d48cd5dc9585cccb437fdf735fc4d7a002a58f7950005925f05734aca10b8b43ded17208948a15f83bb78c1776f75f17516d98aad5027254f7ff05bae67bce18e2f1522a85c2384dce13e4cdb81edbeb213cf1a10cd0d2802f8a655b55f1ad500a1df3eaea2e962a374143a5e65e4bbb4f9c3d74bef1a3ce848ee6e924c24be241d1d22c9a2e964f2bdf6805f82684ec2c0915d4af3b85acedd893a7d8a1c8f6ee610cfcc0e4749a92b27627a0f090ccb41fb68d2ad2b359269cd1184675db971dd69094cc4dfb817e6e680c9917143c40f90ccc308545ee5d4a5478d4e7f4698f4754855328ad1b58febc79608bc3b6894bac3ecd34cb001374591a5b70f2375d8e26c47d92612730b15ed3ebab819296caaf22e82642f6836d768f9fbfef8693edd85ee6a10ead2a2d2eb8f90f1cbee3790ee0dcc4370035d78f7186ca6f57fb641b13de9dc8b3770216479eedcf401e99d65ede5772a33a92dc8103d8d4dd957eab5028f271d228064fd506b63becc1a0e9af919e40940aba9520c8f02931bd8888518b36cf068ded0f73b8106026c5f0f29534638fc2fc8464f83761fa3e731a42992d930015dfbdba27763aef1b09a27cb1331c040ed090e7ca1eb99383326ac2ec610ffba90b6fdd60865878349455b34a325a2f17a394bf135678684810ccced9d2b4059db4d0c627c89e91bc685628877201c0bf341cff0ca55acf38a10674872127010ad99f8e8847ad0255789ce7c41a3714f68a3ad7c33c2f5ac883cfecbc7d60f031a7f0ed47f6662c57a8585602b57d43f199a843a61aa48e6fe4c2d8e603d5e87b506053ab641f01d0cc221cacde8a118399c5a4f546bf794d3256c0b2c5a2f3ebca3f14abb9e3ce0aa7f6fb5b5bee1226067cde3a0dae71b0bf096d7f2c838769e92776150a4624b9c110fe012287d5a93a6f57cea5fe78926fb81c7803de83b01fecdebf92ff6ce7d9326d59ff6c62333f38a74fabe2b1312988761136d4dfd5761eb888caa3fd02c72cff95 0 0 0)
def q17 : List Nat := eval% seedRows 256 0 v17 []
def v18 := (bytes 903 0x3e67e7d36f007637f72dd4e2e9ee68bf99e6f9f63b0b3006884fc165bce8631a5f10438ecc96514b7a34605e5cb08c6d1366de0852666a91ddf5ccd369da618a7a1c102b39e4a15427333e665bd6618f9206e148639a04132334b95eaa6551f1691e91bcd7c92cf7bf7b6d5648a25429f40de7790ff0d00f267abd7884af2b180cb7b221c10025c2f94f099f1d0b4c98bc9fed26d6263d117dba9ce108ed0094fa9f4675050d04c04e11c9e6bbe755ba8ceebab220bfe62ebbdf4caf2e84b48e4316f5a94f525c6ea2239f1769a2134c885fd6d3a483de73b79444b00841b28d82983e16911ab403b20d342daaeb3cb11d84ef90bc6e9acf82ad3566990068748d7db9885b5eef8844032a9dc7e7243ec1fdb93da3a5d371c57b51173b58a21029dadc6644085c0932fb4d4d4753ee5f7778e3d8709cb3028985025b8eb963075430e5031915f81d35d0a8fb2c29b5121f5335686e1d708c0024303ccc580c08702b95fadc23635fd871707372810e3992809c800e0fcb379aae8a0184c8f4369356ed53c583194efdadd9f7e505faa1bb1d7c67821e9d0abe381e7c6d2ad5fac02011155973871b26090e8aa8e270904d481b275d84e1fae1c059ca26b1b635555f2d2fadc39c3bddc60876bddbe35b3e559b79cbc92e7c98464f8a5f93f3d00ddc189f91707fcf0c75096c135391c33e50e902fe0b1da9420af63eff1b107194cec2f4ec550ed521b757fb27e5aeffc5e94d01911f1968f9954a2663b9d99ab12efb17cde004b5f150448d3a043b7cfc66982829f058c47ad08d4054b2550bce1bc1fc009a9fc1da76799d2f239b7adc5c7edb0ed1ee704a13686e3a392e78e7332b890a4fe58226cf1ed85c7c6c2d891b1e2333c08a05fa07a6cf7921414e72fb7bab59617301a26f5f69056d2289bff71052cb52218056334a36e9cc80e62647cd0ffea4d3f533b89a53b9392f6a9024781d8d78d46320948c798ae8fa95b6ea741ae5b95a68faf0485dc7ed7d3691cd70ee36ba2b36a4db6cd423d4f4027f06c6acbfc7b97e09d2d127ac18945fb750271cc96b12fad109988f1b7cd421d9c59f165edbdea57ccc9de9baedea4c86ad02e9241957b1e0b99b227d593bf7 0 0 0)
def q18 : List Nat := eval% seedRows 256 0 v18 []
def v19 := (bytes 899 0x32d469d3b236ee006d1e525ff6a174c4c414269b6d22a847d009de9a5200bfa3cae09851da69079a4d893e3c5c39d644bd81c7b8c4b4add3f7b89f3b0ea2b7409bb18c81e724c6b787aeaf7e3a30791afa501b8cfab6fcedc2dbff120cc4bc11ba8bc86fa1053002df324bf31f45173630750fe1c34c5ad9ac554b160748d29641d2d9413e73183cc5adb9ce2f088bcc45a9870e99266b65f392d9e56fc505a6390fe4f5ee28b8824f231ef4584eb73656f7554ab4e523a45a14896467eb926fd623692c957dc90682951e6a911390c8a8dc728d29cd46bbd7e65043ffee3934d242ba115ab793c9b6cc9ed2e2358400b7ae30a82694c3fdb279b0a428ea0a768ddcea3a645d8e58f879560ebdf98b101299838741826cd501527f90cb5326b8e657dec07d180aeed6903400f01ded49bedd67505f3d4e05c11a26bbbb12a36944714e64888a95b52824c1e4fae981fc5c225d7f3bbb3d4ec4c25c23a1ecc1cb1a2363710c48ddbe1e15d48394c6e389b01e9b7b7ef00310110bbfafa1ae9319b88ad2dde8196955b7b438919a428f7c68da1ba7ca4387973f62964c973b889e3df74a3c23466c6a4aa7fedc4fb44778d32fed8175234316e4140e58b19e7cb94986991eb7b254407a193424d9946533314f9902690e08e9e4e791c7df88da67856b861c4abdc6627467805c1981411289f6428aeec4c1693c87ab7e870c96155251b3f2c8b30a778b3047518eb888b1c196704d44f6f18dea622f870dda16062dbc9e6135df7800e0a72ff5b4852e251961c2f931e2905748dfcc46bb5fb7adb9eb2f7ebe674983949eb5c440106d6727b91afb95e29b6c06174e3bb892ba7702c7b7f23074eb0d53b145c2212b48af2eeec9964a6901aee1e74512ae0818811d260696bb42cad7cd87656ac52f40a424a2bdd542f7f15ae698976805f0f7fc65cea04902d3faa0afd572d9f89b355ed4d4f50e43221247348ed1d73b19872a19aabc06a24c37571e6c2b02ba09288e52cf8edb9c02b8845384540bfea8cbdbb1b62023392fb7e50148cb3fdfbaff8272b121f21c371a941092f0a4aa84d4472865251d2aafaf641f03e464c9d9ac6935219c5 0 0 0)
def q19 : List Nat := eval% seedRows 256 0 v19 []
def v20 := (bytes 900 0xa1167ed9ab7c5e3471f6170c91149bce70ac7b126603bbc50783eaff95df79ac0d410019b8006bce48beee1e48d86503ceddf1976b430084e38ede87e90b9882be617033ea4fc796bad18fcf09b103d249b29bb13c086a0b19d28572586f614501e6302d0776e8d5d7ee795c37f2eff55dadd4dacbbb7665aae5a74d82c8f14b1bcedf48183cf4517dfb93258d71a1230795207dee0862abc9b1a704513bdb76af431607bc8bd8f5f667e55410569d68111c0d0f6cf400499e4976f46818b1d7dd50e553a74650f6fc2ae2089533bc33e4827f7f169aa4bfbfd2ba409be7ab5509cb1d25c9ca946106658eb647bdb08e50363347e17ac2bd9d5b28c78a7ed059cf79ec2b78d5ed92eb40f1f719e0c29b563ac52c8b090d76bee577db1c5f796495191dcbeb5d845352ba9bbc3fc94a386c7c418cb468115725ba57df51bc8893f15243ca62d4eb27fc3860f1d11aac4015a77ee881bbb69ee8eb631d7f5d88f41c06ff9090d2bf76a80394c915f2b425a365bb7d4b50f342532b88740661777b49fdce5654dc38f773dbe11c24a798fc002e7415baedc2f785abad2fcceb015206e85334b95cf67f18f1dca8958a4bdf7ae30ad85f7570a8d5ece9e937c9fbe2bb68aec77dafdddc16ecbc75eec631a3380e57878ceb58d8f0281c6c23319076aff81c5afbcfacd25f37a94c0cd51b74f1915ac014d3eb8ba94cf4f67c43a5b21d67b9f1409c7dd7aa3b7a907b5c371bc109ce3497f2f14d0ab4150b21777ec9742a8ac7039d9974c993e100ae1dc02e4792cbcc85c488f65fa71a1b01aec98a3d718acf47eaa926faf70965c5a1e9efbe39ee3152bfd820a435bbc1adb498139dd113428b854fa8b6d487bb109fc67623265a2a376dec7e8e3abeb7d6621847c7a3c42fc9200ee059a894c2a6de410059e0ba102416ee13028a69954271855a20e0ecc8cd651038a2e35743af1f98a1b9fd7eb40522be939d6ab08e839071d07c9ae41c040ed3e428797f35149caedce005a9b31027efcd0c2c34f6225d5116706ac5618fa2d2130881dadd448ac8cc973f5e03f85204e83266e51cbe0391ffcf079940db447d424600c306cb1b 0 0 0)
def q20 : List Nat := eval% seedRows 256 0 v20 []
def v21 := (bytes 903 0x50777fae3f12af5f7e5ca91c6e51e25ec1924251c101cc65c6f85a5f2ba1ed78e1854965c08041e3f799dddcb93a580968d08943a3acc3588caf8705b5211e53aac22d201430083898cbaeee8dfb8a83145c557cf7d43aa4b0c2f4a7511f86846770be0d14db7d160fb2aca3359d22d8928e1c3fad126267888b626c3816f4263920cd47a7a055ae751d7f53bcf9d79203855b7746733ce6c982877b1f5636032478319a2e03f95005fdaafa0a23066769c76c4f56dc2b25de5e7b10b97d26718869f8c74f4955bbbd0cbf71dea73b08ab62ff5f8341afc91f3f0847eb405ee52623c35e9dc2cd9e9cbac83842f496d6d6084f9151571680fc79f423fb16f5e928710e8718695960f9c3365015b3d3d2824413f4de390a08af919327f4e5be7c2b7664bb55618122d65e795de844fe40a0b31517cb8ccabbdb57b0c3f9fafd6e9f0a7734e116ae7d22609b7dc7ba1e9641703ed8974bc4055b27aa893c88cb25e9d729b7e1af111456d2642c3546a56e6eaf3846822326ad2359c609a4848f838019beef788fbd99dac7a97736f1904cf5b4646955913f21bdd1caf5e367b954497488e7022f6078511c01d3cca90f3c50d360b90bcd706002bf5c0260b30ee7f4221c9f4459f8c2f55e6ae2f701da08ce7bc6b7e9cbcf90f2e7e11e30d9a189d615f6c6b8fa6b96a1ffe51fc1ed5c7a21a93bc6f472ec5d89df936bb745227c33b6164a0ea26235c6fffa38f1ae4662832f3e7df84bc80a1547a6c9f79a3a29ff8d34d8b11def737d084ca5b94a496d128f02bd28250b84442410a570a6aabfa7a7907cdbc6304f7c7fb1ca47e4d40f660fc4f36644efb40428f0ab9f5c32f6b943d92df044f87e7e1c9712282b44fef8737f0be7aeb8e7337ed1edc41ca7a9b29570d40fb7a2d34902434d9f89df68b39da1413b09c3f561ee389627f2d808f56e52f7e73e85ff7b6d10f4f818f0be4eb793a1db83c75599d1ec005b9bac10baf42da7362259f9e937737a44257b312a3106f02d01825054a0ed88aa57e8c64793e1d046076eaa02752ac01d537eec889c243c1caeafe68f43e1d9dd9325f7dba19c834e51e55c34d459f4cde827eb6deb5f4d326a29c406a84805a211c9d5eb4f82d 0 0 0)
def q21 : List Nat := eval% seedRows 256 0 v21 []
def v22 := (bytes 881 0x9fe13c51cd4a6b7195fec7c97ee170199e197bfc7442ca1af0d8435c98378ab97c148201eab4348747331ef315c516f823de79e879962307850f5a0926243c4b0a88439a4fd091d7d38dbf5f02eb7abb77b1e2649900ca5672ff0b38337351bc54900ab610d08d9b08704a465773cdffce9fd07593adfb6acec0d75adbc8cd9be3283d6fbd4303792e8ce4cff3639e998c9042d4c9d9ab662a046b161e8098f559cbb60ec336921101e1b23733a757321632db6adb60256dd2c0341a3687702fe1c95071f78b48c7ecb6df0adcdde6137271b61ce3b8b019e6852950618914f902af5459cf4fd5f194e91086edfdc6a9f6777d401ea6f78bc654022b47459f9b1786aac8741c99acedbc1b5851e3a347572db64d9472fb92c3f88ef35d5587c088b9d7c4e0ba1e8450ab7565b9b977f2e723069b5eb5f76d723fc7f4198d8454b2c2931105f245dd6fdaa1157bedefa4c2fc600a37acebc1c39f9ddb15e7bd6184e106190b2974c21abebc945a84177b34b795f937b0d8d249b4797c4b9791b570ccbbe758f7d31642dbdaa04a93b194a46456d9b6a91ed54956a47c50cd58c018d6c89ebb50659ef182fbb2888033bdfc32ebf21d6b48c92969fb695e4164f629efb685d74e65248bd98cf6a8dde6500d29021d08add79bfa26a817d944350ec3781ac6fa9054f44250e0da59cc3a49331f630e0c94fe44dd4dea27f0031837a266fd3187c27f92dcdfd43a32689085dbce91c6124472914f3bc53ba4db93044e888d570bf774c1ab745ed9c58f4df80da8c82ff1d36749f52ef7c45f581f0429b41e930b6cc7979d26ef20f7475e8b2a7e9e12dc1b0f62306489346ea92ef17e25a2f4213231f255baddb2f315ffb50a142cde078a2895c61390b3941c9b72e68290257614f8dd92af410191e8777de36f27e8691f9ac7b9240d8e2ef56e17e7a36fdee9513319eb3f1c9057b55db0ea93ace8d763f89abe75b2a4a97687ce87d081fb26cff9cc03b559ba3db229f63ae696386dc4a962d6ce611db0c6ee1283d832dad5ddee67f009ecec44709a6cd539fd69b0b4abdcb6d42a43f58152e21333a1f68c7e146ab06f5bcf903be0ed8aae49d5019796b50282 0 0 0)
def q22 : List Nat := eval% seedRows 256 0 v22 []
def v23 := (bytes 900 0x178cd5ba582c2d546e6b00c1dd9f14e8a86018fa1eea7552e284f5b1483db13cc1383e0c8ceab6cdd7e2d21f02fc9177b6c259caeac1d61252f0ebf759557e73992c3962465f9c4167c3a95c23b69aa216075d9012c8fcd509b1b2df7c136f06b2091fbe0ad1e2b599cc15348a7762cc3d9442ca0fbaff81482b5fe07f4fc4d7c5fb732d607cb34a007715049565a579adcac7208b3d3423488d7b91b3ac305bca1b3cd4715b7b090b6845c75f268a215e39ab2c8280f769be9a8719d18d5555c63b364c540cf07744c69cac5622795f789b01270950269b1ee97c570429a0284b9f32268301c06dc0df3145f3111998d15531499b86085dcb50bb154cd7fee18b07964d6f2793486b7c96f59405e5fc4911e01da8048adc3416af4bb57f779ae7a48b4b34fef6a7dcf2b2e0816ee0a0fb394e345fbcde8d279cce216e43931a2bc7707449e954351511b42cc7cb819c6a367c6e64ac0ec591ab4fc71300f82bba4cdecfb2a9a05bca68510ceea7ed3ae36fbbb01e822e595ff8a0b1d310d371468a02db7cefaaf2d2530f8d55e05a3717e6c99257543d358d0452c1c7c24a176e01bd08ace70b96c066ab0d59d36e0f9a3284c5d8aa3620d0e193cfaabf9463f244318aa066e5c3d010795fe9b09e933dec9fe8edb91d2b7f6e872816a8568e0c19d49024509f79d8ae7ff9b7d2d9062ae0de8e3af1120825c31ae2801a4064ac67b9b75673557470499c9fb2c4f6c25cd4a09941f0d45c1d25935d6aedaba1726b9f852d199d18a7c6cb6d85e2ebef43d2dfaecfe1fe571b73c84d11c493f3e3b82281ec768e2791cff9dbb7cf506a21ed0c82caba79499fac0f4b787e119483fb4b857bd8e31458b35be0a66397537435f2e3bd4f805036713eff5cc9cebc31414889fe2ba22bf19c18e4a1de02aaa53f3a83f623411cc5e07aadb40368258477dd6f8bc0c0a38bb3e445e0651197f315d791f7df728f0f2026287b5f1fb122008516a7e2a6ac0a1970be89f53219d1160fedc4264ee2bd1fc89a171d1649386ea516d6fad1f93037e92b2bb69b3a575a2987a888f2ac7c283328fbb5556ec6170fec857361b4c20048c82cca7a5c542c52f1a9b256 0 0 0)
def q23 : List Nat := eval% seedRows 256 0 v23 []
def v24 := (bytes 903 0x3111ba74935293f8adf8dd7341cd13def97c3bdcccf64155d3a96def84498eaac7d67e863cc2a1b7eb9c7671b2a5f6dbf1e99508001696ad74e9c91f22a0a6ce0a491e84831dad681e78772d95ddbcd76ff8f78a7b136b6870d414030d88fdf5cb5439c29a11cf533ac75cbb2904397efed39f6afbc031bbb7ba29655656f7310c1d6cc5777fb65a8f659c4dc9a2e42de6ea05558995e8062695fcded4def228dfc5390d21e6d9d0f970df6bdc505bebd5dcb8a7177d9c3f60b67fdf50ca2b78aea1c2b49b54cbc7dc1addb89de1dc3811417cdc78f4c17041659b0f17af498abad2444d129a621db4f21bfc74230cdf6c4a019d4aef504d3f6267a35d63b925a0163314540d95a13adcd4deceec6de0e48fa0c4685b1fd5697a8f36d5b9d827a1bf25d0a7c6bc1c1ed0d9f3a38cc9f2315d08fcfa9d1d75cbaf14a2fd5f3d992237f943fc561879ddf693d83fbd61d5c014968f9661c0bc3f3f44d582127c5713cd38eb39b7cab43369411959e4407dce4c8c2b782f6207d9a714e0f9270e3d2dd2d7594bf6037561771304fffbc2d514ff3b9ee204480f9830a4b0675cd0c6f8fa94b4306682af96c58b5d341a035f01c30ba073ab6560cce85a32937eb5e6781a49670fa1786a19a601e8b3f3fa6e4be272f0a0cc33d4821010d234f9daafcdbef0c5257d8c0eade569beb96c2ba7864b7c9f0744e29cddc3d3494a5fe203d1fe904dfc8f5e51362ad5f6c7485d84e214018ec7fd549d59f2fbb447c4ef99ee127ba50e1bc6ce2ad929dcbb057ca60b255893dd36e2058e6d46f796713a089364cbcbf3cca2afc40fe6e1eb760a1b66b3fd41fe4f2ab748223b84c22d88a9e9f635e12785ff545b6438ba7f936c64303279c8a4e7d952801d1cf9778034eb3bfab200324776747976f18491d4b5fd97510f62f74928305c5e73d993de1f9cffde56e9aa3d60b1d612f66336a90a9f630757667f319f162eba294b18be51ebb7675e5b0a5e921f7c676ec311b84c91251ab342a35fc14184f91d1e117a4b350634d739d9fc83f6921a66665f02c724ab3b189795f8f3587d50342a6c430281e91a329d7d96d5e70e0a8fde094e13c4cf29fa2aa5d79bbfcc1ea7c82e091c168eccf8 0 0 0)
def q24 : List Nat := eval% seedRows 256 0 v24 []
def v25 := (bytes 908 0x4ad602d00dd520960803f563fcbccb605e83e95643d6ee0f24fbe9db95a8bd1d9ebc89cec306c90bf28c9960f02a9c9169f4a3a57d4fee8447b930c268a96c8a4107f03e2b9ff2acdc5f61f12bf9314afbd817d4bd1fec945bedf9f93eb59222235a3857baaf24f6231e22fcd2ad3b77cf3812d0a86bd698ca243813f6c0e1115d70ba3ed45579df7e0ba7af542af1cb64215a668948684849fbdd32f4c57ded62b44b6f7c4ce9b75bea49787d20bea6af1cd990852998f5f100b0e67d6e31126252adca2d950abba4422834da61a7da1f0afe55089ad7596aed4fc74e375a930d3c45895086779226dbfc62a84c91c4177bcaa5291131482fcacb02edf789df6632635b70a47edd975d99bcd244b9854aa9e154b9907baf22c538e39002a805b5ed60009cd557a19057a9b64d1a9ab5a08ef14753fb8b25a33b7575f7e130fdf3bd053c313bb0c31cfa70d94c5c843eba330916ecf998012ce7cbd68b3f1754fa8d9030bdbf126cec3dea2bf426cfe33a56829a251f75d9d955e8edd49f62b61318139ee973f34092c03b2891059d891ed589f55ca2bca7b4458ed9fdea513722581d973252373004f0370894e973ac2a46aa65ce2e84718f8a318125f3ac9b0a319f0d4f3a08b6d2a414a99c0cba97840fa8708f96fad46a851dcff7219cbca0c5d4d949afd00086281b232a3ae79add723c0801def5d1e1f5efd4c53c2fa1032abce92945e55e3ec509095463fd452d85e194c7818fb1a500e8a5ba1107ad913adac468048eac93b4e7a24e0a9b922e5ff3f94c86434633cc0fec4841e86ea6df846c83afcec1df7cc17ec6ba3cf21d38a9d622c9793a9272098da47e7a859e76c0c6f5656667f123305ec36d62fea784e67af1058400434a634addc4a8ebbaedc8c7470b206e2b6885f34a6b00d2e44f718a392c617925975e20aec0b6ddf525fa118941b1ba2a1bee947939b7f794ba2e2e24edb454350c87de068c5ec18d0f565b5ca7c91e4cfd7cbc4db599c9f548b63409d81c4aa91f894247e7ff10a7317980bd572ecb2b757d304556b437e7cb93928254b1d65b255098112f524c7a6a08b1b2d07dbfc03a74d5f84e292e3f901defaad9b5cc900c49513aa566dae8c7d8ccb3b 0 0 0)
def q25 : List Nat := eval% seedRows 256 0 v25 []
def v26 := (bytes 890 0xb6aca5db3ccdf9cc61d0a09257f21fb1fd9d483a7af0011fffd6e8ccca7d8d854daddce7026dfe97f85419828f27445763db7152cb663cbdcd54d533036272adbc1669ab751841bfcbfc95251d117e5e6c549da62c1a01219d72761286a5cdcd34c8469526e3ad9811935df8432980aa75178c86ef0ab85f61ceaed662712573b22dccb4b7d4267977651067f2d6b2d4420d9094c07acd391bcc4ede59012faf3ef0cb9bea4bec31df3e3d66af9123175ae921f0fec49d9ba741f69e220c76c3e5b5e446a5e052d4123ec2eeedd40e26605c7451c0a0fe571a7017d21dfdc7b0edfe9ff584837670349994242a4e9d0a42bcb206995fe05bfeaaf0a5a7fcef5d19222293dcb551a29829cd2cc0d4efdb850d7c6105d5691d9787d138b632c6ab5c8d9494f370b48ea728f5817c97c77398c3244a01f1f1235ff62ba4896e1e85e26ce87fed3564f76ee43247a815b71dd12292498d9a8db06b34839e937df3d99f33b8c93cf13ff6ba8a01f6d9503ab612b3c2ad20d84922bf4e6eb85eb9bda3ce3e16b9165085ac516e643cc05c511da30af6cd942c8102c433e32399f8f4482dab7bdeef5a6052e42d567af3b56e7b65a1097a5509393863d8e11be7b295b25b90f4dc8d3186958065c6d121f5dc1f100c41df056922f0c7f89e655e79133d4652852a199c5381441d62477ef97082e3c79f0b09eb086f076203aeb414bbf128cc347ce2391219ed2a3532511c136f902c8ec6f1e098c9b5d91ded3808a1ee672b6ed82d2a4e57442d42284aece835d099a4851ebfbc4e5e3afa360fcf727b29c89ad782f3cd7d495ccc39e7e5ce8fae1a7e953a3f2bf8d4eecefb44af9f94b442766138ed2658a418f4c6d32d60d32473df09dc313710be64db3730a10f58f30de9991a4e5b9da120e2c3580d78dcedfb1154d420b0f7a58742a6fef09dcdc22724bcdd3f1a869f6cd172ec4a919921cd6b90f1dcf7a2ee8d8be85b4f3b4d0f5ce3771265b34035d3cddf84354cf5223955a214fb638b1ca274f9965ce1a0604312918fea9109dfa02a2e8f344c82bda935b3bc7111e95f79783280a6c2bcad86c51bfd6943f5e9d205508a84294889e415f551a07c5e058ac4e0271c04489bd 0 0 0)
def q26 : List Nat := eval% seedRows 256 0 v26 []
def v27 := (bytes 938 0x92b43e0bff5090d0dfde81598f8a8deac14d84c101b37907e5f83ae9a6caddc93f1aa881ae9c1ce66567a5cdadf37d6c2fd23e0d508ad3cef47dd14478a250105f78413bd0a270b9bf85211242862c7935d13dd9ee7b1e1e32496505d398f8185f2995ce5052031885dfef022d1df24a76a6837a6be034cb0a8cdb6f09e02938e4046d76ea3b3930c1f73ff8a4d49b1fc939789ca59a7fad3b236bd56bfd94cc9d4c50cf1cb5cb201283897721cc97c4556895f7d8b0c8ec010e7dcbd75be8eafbae6d825dde60810625171f6660c042dba8109a05787fc82732034e364c4adb5e4de2c21f511cb6f8e05f2159ccd9d0827e8f1e9cba445716e833d06df97f7c831485369470b59fb37d549a12c175b82c5015e00e41b62c573389ee4ac752635958e02495a44fd4ccc43faf4795eab99a9009c68dbeda0119570e0b7a48cdbfc0baab6891c5ba02b017cf9cb852dbada6ed73a2945f2168075801cb0aef71f26a94d90f7c1448991536eeb7236801eb7061475e8b37143328a582f4ef017f75d590cec496fb24046052d7750ae2d65df1ed3b0d90da14592659f4a910deb219ba750cf39a3e1d8b965eb16018ed68d93b863787cf245917f356732fe585df8072077b866cf0753cf4efaa41a2624b9b4dc815c15cb9004786dc7943af5f4b12a9288375a4e8e3f7159d10c4819eb336cc6eab180f45a95af69f07db82da6dd0bcf09755e77d8185c62b0c46662e9011e6436e9e5ab52a011c83de74e22960a62f7a179b46f164d7d76be47c21cdb2b909fa35ce47b0273d8376b78398c364988b00a8ea99efe93288d690f4d66ee097d6bb5760805bd338d8bb2954b4a1a216059027b3553468c76d4c0c247029864415a72be6d46b25215d7e4f3f7d65b3c7ba6afd41f631ca98c5caf0a392bfc67d5e946b49b13a77ce29119c33fdddd7a6aea9faac186151320ef98ee598bace4dc5e948634e351314b38d2d8fea053b0ddff42e8bfe29a3e27f5a9daf7e8f74839b0aa4730f642c35c15df99e9e1dcb504f11965292ce8ac2417b6bbad0eace35a0197371f64f3f33a7cc17bc60ce78c8f0ee8e2aefefb1a170a36f8b5d08396a65c02598c16442ddd2944c80c7282179beb37edd72e77729870253a83a94e101e6c80bfe3a3d00e52097497 0 0 0)
def q27 : List Nat := eval% seedRows 256 0 v27 []
def v28 := (bytes 885 0x1df55f85cc2aa485e2ea59b9479331a4734a0b99df595bed05465b74d9f27e1136d258d0c36e6cbb1d31b8d7a98f862d81a07d01f8303fa50f66855fb51578b42d2db69970605ac0e81c693bd7ba51a4439282fc49466ae5697957992921ad764ed9adc69b125172398b9f2a12376bdb8db916822951672128e57880133549054c009a92ba44678b2d5390cf71e3b93b5edac9188fe141f6926331343c92ced2c1dac4e4e10c1ae5b5337cd8a78199c8b25ef703b661e72552a1c49b65540f61f6c29b95924eda7f0d8f12b7bfd0cd51c38c0fb3d1114dd69a2a7655c0227af1e161ffea3709bf2a4062fc7ff23794e7bd15acb32acddd8f29022e8d037d48673e3af8f2831639a9591c582659ed34d3f64ab5e1f93b889891f30ec70e75c97a5703a2cda0993d19ef16e6a503a15ae59b17dea51fe97dfdd15ad95379d1f786f8c42d20d42248bb889dda81f223da7c81ab716bf3e5b38ee7e5f98a67b29d08600c62faea54c2a2a6aeee3ef9ecc456315a32fcd95a6d3c57d0e242fe177cb83e8894b5ae1cd7dae3a8233c3c3958d7c5280c8d778727f5c91b282c2a51c422d1c908948e37a5810f5d802a784ed0a50064b14f264bee3d34b2cb2daf3ed88a0f8b4d96d03ee62c812591418905e4c3fdbf53b76b6985c4149d0fc2f1ded121146003050223f43387d8a42ebd4442c438e50cf064d8abf035ec5a2c1482938c48f9dda3859548115fdd7a90b0c893dd91864c46980fd89793b668fd0cb9ea8bd2cbcee0302f5815cbed012b9f2b2be648504447d373efb74c2fbd027c393539edc296155ca5187c1fcea8d05de56250bf5b53d610d8025c642e33c2f357209176d7ab04a172eb7a3a6e1fa71fbf289c14e5acf9c9101781d98330f78b5827783fd56683e7bc84917bbd195bd038e19094fac9c1c0bf7ef37044616fc0cd2c7302b27ba9fdafaf26f18360c019f0f294d7610b23ea365ec09dfbe4e38c19f7f267497ebbd3996082dadd031d2f824d41ee8a82d0554731c721e16be842ebf67591ca6a7ef20e442a5e5b338ac93f27c0770ab8e40d0430fc3b57fc3fc20ea68e9e56736517474c2f5471d339df0641b5c5d0bf12e9192ebb7fcd664ad68 0 0 0)
def q28 : List Nat := eval% seedRows 256 0 v28 []
def v29 := (bytes 934 0x177cfd6939cda9601d42d3bffcd04939fcdab6a1d6b33a331dda7a279cd2142bdc10d0705d06f19001accf1902267adb3ccb949d490eef7e06f83c5b2d8af21066b5e099865e7cbf81b7590bea09baae0fe8634dbeed06f82af2bdc43ebf2d167ab237fb65184597c442f7fd152e2b1a3a1505048fd762b9489d36fc234261ae02ed61d3821f1f2e9e73eecc1c01baf11fa15b6d18b547cb7c1078ccc4d04a2a6407939300316847d16274377fc659feab86c745cc3bee697bdd0970b440e58aca2eb4818ed847e7c1bd765078f3c0a730331dff3e2b920d6198e4edc7f142c860f7c80e51cee661b4cf3627638d3842a82a53544ac2433b2722b7aefba6fee1aca5a46a8f76186b0efafb9b130410f905b73252fb29f151c5d58024461a19de88d35b42fe0809f2a8c2a59240960129b89328c0e8645832166ba181487bc4f753277e5cdb8d4ed6c96b81b30c18eface3d9ca0a4a46bdefb106cbf9030dd99fde82106afdba633e0932dc43c4e175782e66d5586716297fe4c5b5eeed58a821fd7644bd2e0d2284ee2701284fc28e1ed9ef719deaef88c66f8bbaa15867994b06e3b203cc4a233c601dcdf3483b9f6a210313f20f6e161e297027f7cac28ab58fd5708235a42fa936191df9e535cd3c8f716ccdb50cf31c458e975ae5dbe519a23d4b13e9c3b81e224595e8ae011f0817dbcf2863629d3ad6e0448e148cb0521574762e1fe6e67d77eccf3853cdaf63dee6eafb3dc0959aaec47e4ee748a7e55b8508b590160b92cfbf064a15c6beb6ea4d223878b0a70e32c1b10093d1a0dac271cf839f97fbf85df8c1c4c072888e93e53f01af199c972ea32803208806b5ae749c7aa5333cea9747e59eacc2f4b76972af8120267acac280b6b20cbc4ba49d5014b07391cf230efa9e3d7a5afa990f45abc6aab8fafaaf4706b8bd9f138382026a96efa6339aa838dfb1007c7b6322da7f87ea7f50f3075769464c44b2f1790eccc18ba602914e28cd28edcaff3d31040be19cbc5cb624f2e2cb3f802fcf304380169442c9805c7620e13cc95eac3441fd1833fda1e995e6bf35a5c5c8a16b6c4945abfd94e2ec8dea987239392d0fb5cd9c76684470331ff64bb4335871f66e81bc67be6f7feaa1739997af0bc0b5a50808b4ff85ee65190ccf3 0 0 0)
def q29 : List Nat := eval% seedRows 256 0 v29 []
def v30 := (bytes 975 0x659fd1afa4628623a89998cbd128c2f81375f1cf1c051c2eef7c595eaa7eb81e57ffcd60580cab23d745a2c58071ce0edf9cefbb591cf416c38a2fc8e7af8264398ad1c0cb39e543c841b54c14eb01a4bca1e3094fd36697b92558fc36b105ea020c5724fba8956f99076353678e83e3f0598cc0a904f122aecc67309a75204575908ed32134cc0b7dcd6ec874729510721c15b699952e39fed0ed2ad99dfb56e1ffbf41986835e569d0cd2c61c61e244b0f38c4ea4c8a01d8ad7313900a349b4cb01a3305aa6994c83a1b4cd12c5667a83f321f562e7730dc054799b122a45a51fac56b709aab5c6afe70097723c1290e0c86cac728a90c262303e8676b4a79b6086c8fb4bec6d9727a5e2daa3c551f87776d6586b6c718107e32d26a6c7a844a34dd16948658186d158147bfaae224f777ff17ae3e8b0289441f7da9b4ae245405172ee762fa264db70122b70360920e0d67e6d6371cba080e1d4c901cf44975d9b1efd77f5083a4cd076a5d9428b4e62e4e9ca1679dd47f61b571db909568b8dcae2409676da5c2c28eff2c85a7ed2e99004fffae5c2c47fab3d4d23e95d4331624a6a947254fe1fcc9b166c24e3bfa7b61ed6c34ed6c814866acf8e719bc8e3f94f82794985a59209bbb7c95113d61e54e7cad828f0def843c8695d664a726875fcdb805cad51f5fd7daa82e89501b969263b47195425fffc9a56fe6e9cedd904ee9799db51771385632f2a61ba4237841e6d9032d45e6464cea6dbb026223f351fa8f8884e5d0cb42357411724391ef2d6fef3e51a524ee6565a8fd2a2397bac66c717dbdd4cdc6c5baf707de5d2acb2c70ba2ec7705b060ad0dbfb150d951d56b93b02f03e7aae820b752c637afcb790973447658bd84bfef424d27c8c06a2b21824ae61ab90b9a26dc6bd0908319c2bb415ddb2f1edf150874c6cde67b774031571b15dbf8fb93aa6702665a85366d59837e66d1819bc71b636fcbdcd993f7846fe68456e65ec0643f5709d770fb3e6f257c79f0b8b4e6fff1dd86fae3f352d56b69ae2ba8839b84c45f1f9bf77382d0060ac6d730f79565026731a5cd4a9910a68227334d99b881beb86fd3212fe878d4d90a3dfee37ad1440f772bb7051a7c9c84ef2e7fe2bcff05701e0c402067988f9e77db8038dcebceb23c208f01ffa44fb3e934d1fa19f14f42b70aa9f1a5faa70a732a059dbc 0 0 0)
def q30 : List Nat := eval% seedRows 256 0 v30 []
def v31 := (bytes 949 0x29bd8e4b2611fca6954ce330795745c75c9562734b7844b7528ce2acd6cb5f031c0985e5b2ee3de8217a5e90277093d1d6b0afc75df12597f615201021ece464154cbc4de73eb01c6e3942f8cf1520ae1c0cce9c80deb390b880d00e1b4bd6620a4bc7bcad8e8f78ef82aabce98b2254f3f5fc309dd20434aa9ed7acfd7b676d17a0341b921387afe39faadc85f8a9f667946702179c90dd8fbbbfc611939c3d33a1a63e90e200c9497bc8e5605e4e61d1651b44a61dd8a8ade07625a3dd7c6deba0f4f6b08f49f06cd04b5935f595402fe343986688f5d2786de03437a4f9a68d92dafddd0109be8910411e9da8e24b75de6bc4b6f20e01214afafcb3ac9f59c6408ab11e269f595e768824288a2c361a4cf434e6370a09dd89f3bb71486f6842c1e2e1a5bff6a681b0861976bc8adbb0dc7a4e9b3922b9d0ddf2cfedd2509be5136f58482e966582d8f49f68c0e6d2264f5070d9d7a4c010e2d8b055980b0501814bce0991dd7bb4f1a7d4862b3873b810404ce1ff731d25017f6e80227527ef472a6b4cd47ced53d4a7da1884544437c45c6db3087a5c64c21ea70ae7bd84fb374f288ecab336ce4d3f78e41b4f75fa9ed1e40174116f26287856679d5f836c5b1fd39db55c43bd814def15cd73964ce89275b90c473aedc5bf3b25fc2985e597a2b1c51b5e3608281be5002ef25a76b25d73056273d5c1d9d2ef7ba509c116fd2af7ef8dfbef038316369851ce73503a3be102d698c3117604818a38ee4c5df8ca9fd293257bff2d03226ec51bedfe40c746bf9f512341e67ca74338e51b06627e52df6038810fa8ab35b236f27e214e5c1c599e91865ad0fc4ad08306d92b35532f4bad34ed3a1b40312eefb24a0b4eb4d51081a8f3b90214b92637ee0e78a60ac37c11369820676a6fe8cf48b15546ea60779a379ceb7f2c91ac5ca23ac70b6ffa06c44e82c216a8dbcc3f4d1085599e299996a81d46952ae54bef92cf2146b003b7accff49ca7fd0607049d683bd09c97d9b88a9af147336b91dd8edbb28107a3f4eacda4cabd1f9a7b48f0d473d8597cf7742265477c9824bb1fa938c673e292236b4c353901f2e2bce90709a5577ca979d0c975b6bf3e4b486100db9ca10e2146cbc8066b4354bba3bf90345a59a706cbb4d4933216e1991ddd9489e7def3d 0 0 0)
def q31 : List Nat := eval% seedRows 256 0 v31 []
def v32 := (bytes 951 0x29ee3811dbb9945e870e4b90123c6aa33b92ee468c4f3e4f4c79979ec862d28d7cdf1118628ec58de428430159e4cb2192bae07b4c13921fc067dffd30b39cfe8c576c187f7dd07ef4bf35749fc8d96642662cca158bcb8d48e8d96a6943c533cf7cd9297f6e24601cea52492189f9a615cab7231c990a1f0d317ecd4e1f4958dc4cf8cd57055e337704f49cd76c31ca36400f1cda10116f0515a8b48eb21ca8a1d9d3df43dbb8eedac82bd4e28b3fe1d35ebadb95854fbab9afa58bcaf75da49183c54c258c05145e2d6c26e2923ab25c0fecf2c860a216a0bd7f8d9cfb301dad0bfb5c4a1e7587e3006c983c301c88df58b21a56feda89134c010b439df8c420444a737a55985ee283a4764e0dcff1dc4c060551f4ec3e8e9ff6d481039bfbb0b376708b7bf8ba98cd7db784780aa8e301e53af6af481427adc516a4e3e70bf6430f41e68121cc1cef345c43e7e9eb5b7526330a171ec6d4e31d8beb49d40641f9a7d240943ef90e3e86b807ef0f7ed9230af66c83760c17003c7ee45a27b22eb0293090eadf7bac5367ee3fe294d26773294619e1bb7723e2fc4c4bdce8b27b23d76253d2f1f438b69c9823b162a469ef7cf57051de44ceeb3ed54dcccf909990a8f2ebdae70ab3cb21471653b3a91393296482cdcfb62f7b6311c515beabe20deea40087d4ec9bf43a7bed0657763b01c46d5280005e1b8e1bb31a12d57ee9176b7c9787b42d6eb175c2dbe4c8c16d6fd7d3eec014b10d7b8b32b728759ebee0c4e9943e558f100254944e40d24b97c05ff21b44c999545f30371088c61554c50a46f2d25970f62943c0880015dc297eb5e857804ef4aac10a71d9ac3996780fe74e22b1e27473157d4974479d2dc878f3726adc5c252c9ba8a724a4dada39bb75e4575b3d5f388428ed4846bc3e06e9a00e91c19853eb53a05b501234ba43b33272d76c4668b82bd3983e8a2fa353f4b76afea13af615df4652f092ce0d82766f8ec31517864069ad47f4429f97c91ea6a13aefa6f5744ecc9920bd4c4a7645bd9fc2a22a8af26cc842c2a4b0e5cb0b176a5a6ad4ee147bef3b84bda736970acfc2e53b6c04877e82d203148d76afbbbf092541b2bfd351c544ea6f7081c53cae71b943e899cb00a94c22c8cd368b8adddc286d2c1832a6ff29cc7b15b0929b111041ed4c526ae1cfe14a492e82e0 0 0 0)
def q32 : List Nat := eval% seedRows 256 0 v32 []
def v33 := (bytes 921 0x402798365917d8482e613b5a08a4e8e82063f8a66972c039e585c04ddacd865c2419db601848fcd94ea0385e47aedaddf4912d0b7b5d811800d4804ada4fd4c50041ecaf3ff17d2f9aeb43df7d562ed5d8ae07eaa0c5d5212ac24dd6b3f12683bc6b3c44e3fd0a60406bc968badbc3ad899a5949b575bea9f895ede26ffc16d3191e8d5279511d395e4f1f49e175a7c5adb17b81b687e6bf43cb5636a77521d331403750f23db52113efe2c305c0b3ffbdd61817eae82d10a4375237d110809d2321143c653aec338a9b128cbb97f57a8513841451a313f9637ad1ddf76f136f767125752fabeabf24bd16e612988a24d54162389ec1b8f13e7d94b8be02c7e11d25047149ebd1a157abbe547240f4005f51d6363ebc1c97ba436d95843c40d6e2ca7df4ca6f1a6be7e24c4512e9362c499b35cd86d7eb69beed81398a9a37f3fdbb17ee3069cf81ae430d37252155faa34584e21e2eef7891e8cd784fa93aca925bc6a4db914fe7c0d3141fba6cff50ac70148f7a6f77f80548a929736737eaa58be13a8d38c7be7c0d85a4e0d90a71b3c1db1018d6bb7111ff238c17259d32d269b8f84c51da7979245284d30444e573318582bd24c1b5a87e499ef5a1fe67d8adfc3f8abdf7b346d85647f6fd5ac5322db3e185ebe5c8748795fe6de44ea6de8afbb7d8e68a04e8fc7a5298b5e5da7b5f8ae52bdf4fd753b230d11022aa484089d43ba821fce77bcae4586c36a7cd3e0f56d63b4e64d7d9e68c4da815b7a2caeadbcb4a72eef598841e33fdefe371ed00e075397a3c0bb79252cac9c1969c84a72fd265bf978108b75642a5b474313503c264f5169a29d2a570711fc19e58cfdfce28a6d048b1bd1d800baceea036afbd3891cb1a9fc947b38ce3a0bf0e0cf5872883b5b1676619fd2f9b8f57fdf47d8c1b929cc9742d9e545836a71268d460ab308d5462093a2f4a0752aefdb5956453ef7d1a0804663cc1946a9c66e4512a489059df2b7300e84be7c089e6034ae14efa71888b464e6d9ce7d13c819735f28b72100f66ed478efcdb66e601149ba9812ff034518c8215c965099a6434426945c735a68504a6c26d67a8932fc5814e278e4a6dee6b079bdcfe46fed269958ed3a9d412e5ea6dddab99c42fed569b3787ba512 0 0 0)
def q33 : List Nat := eval% seedRows 256 0 v33 []
def v34 := (bytes 1003 0x5088e04e74b8b7615b2dd81ab696eca4873ec5eb7944f3ebe4c97a3b5d0a712265beb73bf59dedc0fce71178b1831ce1f84fed4f135fbee18a9e572242550738df1ec84a0c11935dddc6eb60b4decbacc73e8712bedf43bab58a3e97db882f881c756b2e55dca15e853a341feb2720ba372523d6f43c277705f4ba17009cfe34772fbf01ef89eb5f5339b6cb99db6c1787dce4c0449f939441bc73a23d101fcd148e8c4fa5619939c61b5b783f38157b058f58755ce559756543075c69eb3181cacd3144d4b559997afc7ea4cb33a26d74256d715bc058b7700e45efc3e41b1f46b46392482f1687d438271577a6101061860a66c386aa2de4e2969041b15050eef878c1b0cc3323421cf54fe439e58c7e5eca0a7010ef1ac0f2225d5850991b0192a2023e16e1920429ebd6c964ac9c967cbc53146269e462a694aa33211fd689469a3dd903ca51773e7476401a5e19527f7c738acb42bc5c7893ca3211c94db99cd34fd136b11a5de24a08a5d22838ef58c2e5bea38b897cd394b51fdef928dc9b482597942895da20eeb14c33ce7357cbf60c14c7632e70fed04fc760878677982102bfb42fc12637345d88ceeccce7130a0c7cb8d69dc5f97be83168ee35e2e2499100a54ec9b4111ce17ad8e2f3e13b7c76565e6fa581aac62d33058ce8e4a5d17523666898fbbd5df684a788fb1fd65fb57e1b67ce52807a63664ce30fe24ee5c630479df59030504565ee4f6f841d0e066da231df17c4624b00294edbd665b218ab208de56f8526eb5b9bd2553a273a82a824db31ad3e35027d2ce3de67aa9a07d542a782c6f0945e2a76daff23b685190e3b25b215baa8cd576bad4d7dd84ff04ebc09364093498bffa09924e139e654be1ad46a340a9b1acf7910d232464a71a0ec083fa800f1e063c29fff5ea9ae84f14259de72be1d34747f78269962e2a3eb9b8fbefb6c2b3798eed5adc758496c40a3c338236297c8f004ab136b0271114247593d5fb4077d7d29fc09a5505b46d69856dbc0e3bffa97f4ec68752693600190cfda2ca3c342a6d3661866daa4c2d996318df004156b471d60bcc77d1bf081c75f95002eae6486a5b98b30c24c09033046a4d77e247a81a145669a9fb9ffb5217657418a39fb00af258c1930100a170b3fd68c1603ae4ae3c477f87a676287ac505ad293c003649ad23b4ec2a97d387d9d9065b68308987116b982ad957bbb943dddcdf287f32e3b333f3e64266a06d736f9808 0 0 0)
def q34 : List Nat := eval% seedRows 256 0 v34 []
def v35 := (bytes 999 0x1890e61f23d3369584535c15129850d0d76cc3dcab90f0e101e1768f602955ba4fda0bddc8d5bd71caca3283a710cba30666e5c0ad181ef7e3f63659bee405ad0f8464447eac65075c5ad8a456f89393de260303b61416eee1d3f6b48b52c967c5d2bbbed4d40d5b07286abdf7fde588ec89788a89fcf78356145b8783a0da3004dd792a2cdad9a3005099f306897e59363a29f8ce96afc68d1eca31dfd200ab08f0835332114689b4b3bd5c201832288cf27e4d130ca54d901009c4a3732ec7e567b8f162bf2443cf0228ddfa7598241dced37413d486b53476d9dbd92204b85b133701caf608ebcf950cf078b08b4002f7c7536834929783b197cd4e22cf3ff33c98519a06eb7670551a455918e5e95a6f86dcb76c7e4ee34209e733281741420ff89868c46c6f79321396f7ab336d37a727b1741d48da8b17d912266e719143c7550063f908cd8fc4694b406f5516171f8d4838ba9fcb250e6611b2cf378c9c0250bf160e05885b42a53967cb45a05c7aba77d49e184b57ccac759b6316efafb1e8fdc22c2e5c01904f14e978cd7358dc5c2f9d36617837a291babe22f8e3e8cc54f82645e9875fe26eb31372f80e492701068dd3e14486caac5f5c2cf5a492b8520699b10f9b4c1f78646791b024357c9d4c969c1d3a215a597cbb59ceb6d26b60a64bbe312c30467ffba75c6fbcedef20eb9edf0d34267d50570d5541a9a8bdcc0fe3841200a405d6f4ad5e90fc8842dac84f6b685ea1c59a23be5992de01b39391fa6616d05c8a7924498f974f97cc9c487cadb4692e3357a32b02b87639f512a9ca864f17a37c9727328c310bbe3929b912ca320fddd14ab8f288cbf32ba2625ba9a7f65c468f42fbf5f1db92820e8ead958f8b7e6268a41e593029964afbd4c7ec175ff2ad72aaa847de50dbe954bfd068b90936bca73c28e1e9737f0dbedf35a1ed9ce3fa561bee414eb8cbfa26f94826155149dfd1f6488650ea86441138c8cfcec87a0ef27e97d9da979e8cdf2d1bfe781bf4099a0c18e4de4d014d2aced5ba166133f8889360b05145bfd7595765b79659718561d25a914e541fa2d434e991fb9cd67b51c520adc02fd1ff591e7804d2e6b2f653493e0c76688126925dc424efaa352449417de6d183e5efe5ad867042c28254da229c8f2c8eedcb3d028135910ac85d0bd58d1000689ab1c6d717a84f9635672fcfe50e92ad04c1d99e53fdefdf69658c69c9a1124e5 0 0 0)
def q35 : List Nat := eval% seedRows 256 0 v35 []
def v36 := (bytes 966 0x4bb184e88799fe904da8e25feaf93f468869f22ee4baeeab2358bee858341aadf6ad0b3b56a72415e3a27e1ff0da6f5216bc7ad610172d607ac598dedb8e274f6095b81604b9c1bb470fa0627e33efa45d5d012aa3fe835c9edef18a444fc8e0f8b668a674ad8a24ce0ecb504d2e451f80e61233df78dc8c7906f6a63ec89df9fc949d535b53c7684b2242245b6a1e413c989cfe63e42c25b43f76014036853101f379c73f3030ba2342e10dc961e178905587f806bdf26e535c3149bf0e38f358e4c5d4370fc814f230f5f77fb5582d4b0a0e9ff73dc5c288529587bd5f9a2a0f3ec05edc78a7fd6134a45a6c46b2478a105e13596ce537cc1dd28aaf16a543ad0e8850b6474e9365582092699f46d9e682489e771e3f758beaf69215d8c3c34a3cba20b7f3e8dddf4a9ad1c64be24930f25fc699a3137a576676547675d2f4a9d523dfefa4bb8602c358e7c19a84a0ada6f244fd237efe60835c3e0ceb496bb96a455a80c9b4383f0c6ddc372024295e87e9eda752d52ca7e017254904f5d44aaf1b727de263ad2371fefc116aa51ec279302cb184d3b65769665fa2c7ee2008eb7b79f9e6ac0ca1557304e9772f45abca8691550f075a8e4b7be1574f6290576e0fd0471138f9ab3e4101a4be68a3cce37b67dbf7570b3301ccac9bf02836cbea70ebb8cd39403bc63a03944ec9f313af172837352b633a15b2ee8aa456603c627c844845603ab099094f4b7aaad7371857b0c383540364570564c5b62dbbf53da7e61f2621e0f5926c82901f41c332d601fd52ce77e61120337410f393684779742d6b236ca3cea11aee80bb4aa62fb93fcb65567a45040ab11622fff9cf7787f4b819384b89611e69a6d1f73c69b45992c5dffe7237fd66af8eee0436b202f58d2b7ad468db3ea6a0d4714aa4f275578fcd3ade006f21329405d5dd2eae42baeb428f17f7b81d420c67d9594eca1def874d7f34ca582ffcd045c5a4ff42f3501c19675cb013280a163b03248274a3fc8e595d3a19d4c9eeaef64827b688efdbf61f24e1bed6150c7aed70eca1b1770995554e1a1a0be8e6bc26a2d3d6af3c566c192cbcd1fc9b346f6cf2c5bf1ba5ce30be6349229c18d483e0a6c28cd23925cdaf85e5a2507cb72c16d41fb80ce8d574bf0b1c3e60fc4e08793362c430909c5ce4e0802db00ae7e8fa5346bf2ca7af85f7b43c3110eaa2777d28ef403afa2fb8f57aba7d6 0 0 0)
def q36 : List Nat := eval% seedRows 256 0 v36 []
def v37 := (bytes 977 0x132b4c65b4b634f67718fe28899fbcd92a9c677f9572facd8ed5af677eda29b2440b1f0ebe22bd3a69e45f3fb74e5bea74a0721c5579f3ae7b9a620bc168fedff5eee052437c02d69e6c87b921d1d05afcb4999d3e94e7216a7ed28f2d1b3b1e0613f50fb5fb31b5b0818d9715460ca2e74abe4ce527da9c401efef098920f8a799cbcb466437f0dcc95bb3a13e1cc34a62dc7fc43287fc787581af4ad54c20111a63e4a3a4a4fce4007337eb6b656fcaa44da8b974972bf11937b47d81a1f401537ac5c2f175379985e9e75c2e98048d77092c4511a7c4f538770782fba68386610e0f87bca65c3f1fe5084ce053fa2b5ad09b9d739dfdb3e64a7d794bc702c06835f10d149b2dbfe017bb76700a9b23c7a65ac2e63f8ea84dc5518a24be12a7dbe7165a6c7db9cd46e261365a63b25189de553bd8b609efcf509bface19476ab57b63e19d0014b06bbbc2596332cd493f68602df8c3d59d52e616ed14f239566ac49292f2e57a938e7457e021f65edb3997a774c8aa4e475f57884d4090ccf402feea8151fc7b433f988cab41fb08986a1a5235f554f944c04c37df3bf0163f25b95d2cec15d309695e060af168b91948480b2b3a0314ab6749cc9c368efbca2464dda578daf9bf0279deea7b9e03f5941fd62cf739022a31771bdf83854e5be6a250beb2cc4a3030892c96b64037699b95fb85119150ebc02e7ec3ada4ed3c962419262fdb5a1540889f5289a6a3c2a51a45fdebd47890845555f8b6ae8d8d470966920c66a8e4135f602cc9d2622df94d269004dbc90028631586f3e06665ff2d96900cce02d25e8bc26bf653368e272bcf7ffd5ee4bf915f9f3bd0a99ede470c8a969e867089ca50ee48860b0cb583288c9fc44c7172407aeda872f294c9558b978375b29453c44878cd9769d226a88617f91c3f1c663347bba46b622ede2a82326e51d3add9146838f4fba665cf5cac2ea2baf5957bcc9e95513fdbf3013a8580990c91be4f512069a41076f8fc485325b95e2e42043c6eda9f8dbc82b638b06d24223af76f80fa508a8c32f152a10c36ef4cc1f2ecbebc4e6339692c9b9d9d800ab0f0e55f858f51253b359b4145f37d5936326cb5c86eff15e26ffd8481c3c3e7c3a9a9feb7856fcc9396c412a1c9023f4c90d008464111b57439c2128a80b6c142e6be7cea8add0c6fdc33b415d64a13935b74f4a7981c79a6e50b21 0 0 0)
def q37 : List Nat := eval% seedRows 256 0 v37 []
def v38 := (bytes 956 0x53732b44032bc44504a8d73f155f942e430f3458322d3975ce30dc4e99b294146443f4b8a0835a03eab8790ad50d8bfa8306285f54b3badf67a899e52ffd80c17b2dcfc7c239eb40c0f5d0e58c8f7c26460d2640507276dcffd194c314da2978402320f15cad23b68823e72310d2cf9bd7d847b6830791e3b367b316d4715daa44594cd52600e80aca794e9fe90538759c2d0851378777bbb271ac7d7ac44223526e6f45e0223f8484635c5353fa49bfc047cbf082e3c43560c0964f4164dc3c849f147a5117a51d178ec35f23a4b1432a70ade8852ecda14ec1fd6d7a43b207decb8e85d91157272f142f395fe75cde6c03f07042e9340e735be28cd0a91602ae8d841cb6badb112cc7fbee20112d7bfefecd23764052b1ba746e70fdfc4a714de406bbb2f1c8ec19a76541fdefe4220c92b3749f6ce9337bf860bb9b30bda1547cd425309d3ecd22ef3ba8de7b87786af312029bfa5178738e8e69cb58735b78c9a91d56ba42f45c92aab6e26973f3a2d380f30b922327fc346374b85f7150df8f5b83b5ddbb6ac9802b487702206513c691404d15684df9e7f52d27613eefa75cf3b009a39f56bc9b77fd4d6a9801c6d3ed9a5d8b348607b86230be784e096bd2a16a398128d9bcb2f68f0d898474c4cdc33c065e4621244b67360a4ee20b61ecb24967647c7b5774ff4be2270bbb70e16e1f4574f83db5bbf6c536b7b990bcd301c0928a22a9b168fecb10e13f5cf35623b5c252fa70b57cffdf73e21eab3ff7443ba5a4eb86d2c740fd9c242d3866f1ec81872200cfb7028d5bfd143c11a05842b60b26d78b695dd0806a775f8b3cdfee6a628baac2fe00f626835b754b661796a65bf2d12aaecc43365bf35f3022fa382868d0b4f85283c176af2a1fcc0941a41d267e8f093f89860d1b0ec05b4a221efa5532cfaaf19475e3b0df407317d65df0e413cc07d242f11c6ab9d23badd7173ef7f5b7f89c7536260df074b56c167c17500c5c8e984d980345811d96985c6be23980713631601ce1d1e8b39eb7a1d922c7538dd9430ddfdd121784249cd262db3a257c9dc36d1322c7cc2eaf5821074309e5338e23a1d3e983493529ffdc9c7f954a086d014ab9b178b75b7d20068900abe2e2e8708fc37b730c62b49b4b1e400e62f0ffe5b57682e81a2aa4490bdf1225c473c809267649295a6628d24 0 0 0)
def q38 : List Nat := eval% seedRows 256 0 v38 []
def v39 := (bytes 979 0x3d9c85847ba9c9326be51e687da11faff2a29123c115be21138492857ebe36b222c95547fd513d59b11c2fb3f15ba92cbd18848f54c3dd284183da0c70c1f953d27e31dd23b021209f82e9c192938a7babdd97850948aca27e4f9808088a8cc55b6364aea443c44d69967eca0de56a9d8eb6d7dcfd19624c22641d687793d1f460cd7088cbbf1715097a58ab6f4a903ab6f1167efe5f2a8522f8b69e6371851d0071e3d0a3715dbd5a8ade956ab2152987d1a986de02de3ac077358d2d0b1ac9bbba2f47c572399e18067f8c30f54a058d67253cce9042059c61752cb19ba86456b05b9d2c2c0f1f4990107c3773b3a2a6766f961b631c8b756df7ad340ecc7780a44cd7c2029dfed502c71a9a4e97e6788a77a62ed3c34657ddc66d11a98c89b870aa7b8150381085780ec6d4d354466039ca2d90e56ec7b4dd0927fe79d060adb60fb286f375e406febde5cbbe15cf80bcfabc837653a635844ee1e03cea550c91870b8c212abe381008c7de62cbc737b84f45a6d11f459e66f5c8c9eab95650bf2ad02581c8eec706b3b44636858e8b237ab4e6382b9ff7cfc435bc14ea8f2c951eabe4b82f8e50368c092dc3cc78d37e3240bb597ce3ddc53d749d103d2231bf4d80781a9d1840634d568134f8cb861d611939fb6a0237bf89f7d5bf11b3f2e122a804813ab23486392a8ad9c7aac6165bf06a36921aa00320c29ff029b780e38ba6446f28f0bffe5ff78365ebacfa1cb03af733266087e598d7c462cc31d84f56d3986c31228652f85a2fcfe0b8e902fb7a6fd11e560f1311a8382b4e0493fd18acf0627b26066cba2924b119955f0da37da3916b65539ce6ca131b5c3f563bc61c095a4bb1235d87ff951b74353bb6c279263e13507f7eb3ae5c3cb1f351463c2e9047f3c2b098f7f31090dfd867883afaeb26e8a5552e2546096fc67af33d2c8957af95e48c5bc5b8ed03ca8040fd7589cdc5b958059bfbed9031b0cdf35e498adc92fbcd25fdebaa6170c63d84658fa27ffd821d66e946d92f7140fa6580c912ba7761125b3ae5e131bdfae9ad003747bcb43be6f08ce68878bae9bbf89b297c5e1f49e22c33364403605e81acccc36c28713a15dcf4716f22da2f9524e10579f5b059c9429225dd0719e4f26e3422b5519c7ca417ea8bcad1b03498eff0cc1c4dea8a07a8f3461b0c7e3ef069aab57774f951e5f460cfe027d6539b05b958cb218fe8f3333a73bf3f8e 0 0 0)
def q39 : List Nat := eval% seedRows 256 0 v39 []
def v40 := (bytes 977 0x504c4a698a1a0fca70596be32b7bc8808da1237d4b8dd8963c8e1875edc493da75e6515404b83595b5a4e9a2d49ba041aaa52142a50d3e3c489c104fa2a18b2b09c0e0efa30b5faf88706f35b4d0ad480a3c734c7f78d818d852a3669fdefb5f57fefbd3f3fb74cc296342ab29f25788cdcee67e8c70b3cbe7d1e360cfb1fe83f991b558b0331dbeab656b99f3c52a96528406ba1be7bbea81d62c1900b66f9327ad80212491569bf8c6c156448f267e7435734488e2984223e8f7d3e34f5890a8b2440d998ea5b4694260172925c7850219af4370ab9d990ffe5128125f236c44b3bf37dfa04e9e3240bd01eeeb2c9906b9aae99a02a592799d3aecc0851e106a2804f7c6ac1f941de1f6ba257428bd7196df7c896f2e621c721495ea26b14517d3058781e5af132086d7ff1c2198c89725ac588561bed303071e705cacf4e9a815c242a3e4d6b68b818591dfbbadd2c5ad59a4fefb4bab3977224f62e43afdc154f3afed9630dc623c056b039723663c224842acf237b4e6479dbd5eb6ce0d6143fa91b25bcd3ed755cce3cd1af2cd0e712b11f36186ddcc7a72bfec2e5423b1e6d4a2bf7858e1892f666cf6f64e49854534a70c66189f1b88f9f3fe2c20b4aded023fd4e58cf9ba4e7d31e8707f4e928c23a47abab13e442c1a9c9ffacff37b367040c7ed0584860e5a8f4e93978947a563ded7ac7e6b30bb5f92e4bb728bbce881df70183664f8be79e0da267b4567f6f4194fa4991501047312b09bdf17970bf6a1101ec1338748e68f0fc1769c03ab4d84440770fc0789ed23424ae7e80372c5d068e986c8fb060be0b023aed17d0fba027dd6a38263282b544808e1492d73b1843616c02543d4a8acfc5d237bfa006ba508d0f2b624183691257f54301b657ae35620a3e06b9973d8689f52fd82ec2d41908c07b511987141c382d3e17ce7af7ab928be43484a4d7ce000336f5720cc125af5a5991c30fe7bd5d364378ef9dcd64ee669cc74886f651a28b500c88229ed54e73363c202fe70a226971f80b719f45449867536e9604a7608797524237e013b6434d544316782d45ffe36cd81bcae5e0c1b370fe3baac8998b5048915bd72b229db3bc379cdfc820777080154c90360775bc4b9718a804d6651e9630ec2f22f3c411506e6eed6339cb770ce0634dedad06c02d60df850cd47749ddeb2635234c01b5c5efc0fcf10455df00b1ab98daafa1b5557a4af8878 0 0 0)
def q40 : List Nat := eval% seedRows 256 0 v40 []
def v41 := (bytes 1010 0x393cd3e67af50d420c7bba555a5fe74f757da70e4772d5ceee0e4a3a802bc20a2f214fba5cb6cded8afb03d333db4ba3b3287ec29b3d4769a57df4cac591b60b48b6d71ee9dc9ce0c0f5bdd8f1eb0cb5de5ea26a83f9d2b658b8b3438796929ed7e9d9e770de2427257e73992390fed5dc38dbb4869e194885fee33dee4c1b088614af21087027aad15b3d500ce058f375fc5b7f52eecb29a0982fae14569c4d7428f3236dad6d5f87558e5b2821833dc6afb22fe4f4a36f29d09e3487871af5d804da969bff4b5b58774a2d481c71440e15a3a4c0e39b172b97f76fb729702b8fe70be0f198d366a3ba1fe1e5f7ef670a884c91acdd1606f1bbe7f5e765bd015460e458805e9afaf4dc6993bf88d0dc746400256944cab1ca9ae6fd523c5841aaf9b2341e754273cb98e94760e3218d751b35be6e7c94b25221630f7f8bcc4f2fac1ddd1d50af6d62738d0a7122ba8d4e66300011a3ada7d25d13bf733e831f4f79ce1295c55943254935236027e21cf6c71041d14b3476da780ad325fe57ab6a5e88039fb7697a806d829ee8afb4345eb5c7187c790baaaf118e0659a79357b72163752e7d083a38402e96ba93afb2588c31b0258699a04764cae896ec915719444a97532eeb8845ece43c91a512b50bc09271fa825a26b6e32d6a530756e1b8d2218e08401e2b8fced6ce3213eccd396246fb1eaee19de9d180e23e6832e3c95618b3d6e6abf843c9e35a8d3a153bd7f70bfe6deef0802fabf0b282e6eb760c5753e231f655f1f71bd12b16cff1b16b3a6ec34458eb6af07e9b881c85918e3eec72f331cfdbb47225ae9c9dcd3595d5dafd4ad66309dffff68447d24fd9c2f83ff027c786114e1b4b638694a1f53bd1ae3728a93d3924289aace6337441605118e04f03ffb4586189b453b5aaf33da3e2959b55d58fec24fc764a019e5401bd8eb59e15587265010e44d98272546c504833c68f5117b11d6183c2c4465e38ea2f05f1b3f5423c73fadeb7239f5613ca07a54121e3569915f504a3e7caaa69eb6573a015a90923cb2533eedcee8844a8318603e61a50c4f4cf9ba652ee2cab8c8d1ad60192f98cde264909b2b45c5d4654d7c2491890a539bb501d22948c91ab685f6aff0b164d42e7d26415d950cbb9cf127347271d88046cf497c4b064f9072a78d1d31634baae4f5a67b964665e49bd7e6d2777d8384fca79082a42a2f68d8cbb784114e944a0e5e14278143d1e3631e662462461b46660972a7618 0 0 0)
def q41 : List Nat := eval% seedRows 256 0 v41 []
def v42 := (bytes 1008 0xdd7ed00613560ba0d8b91b3ec8064c0baaca5d40a2ce83981737f8039f1cd671d367176f29aa7a9c9699bd0e9754944b4c5b8cb4f097956af628f18826279763b1c8f0d479dbcd5bd456f8ba9abefad21ec4023d6255933c4d07296cca10559652187544e952db7279bdf779adfd984f9dd218817c30fe1b8a42270f47aee3ce73dadc9630c4b9cb58b720c12c94057be7fd91fbe4598b285a6f8069298e7e74db37f0dd8a266261381d82a287bf74e75f235183b56aa44ae7bf99ddd0e98d9d07bb92a5ca2e314ef290aa979b1b01e4a3b949893f7eda17fc70aea2e719d43d7bd5a86f72e0386ca0db95fa1b54866e0979f10c18a3314aad319fe61448ae6b2894357e61476bc819ee5a52bcabe075bf343ae4ccc5f84c187cf658a420a38d39781df63408a2f081aeaf77ca5d00f7b7c8e54894a27fb2c4808102cfefa1f50f5b0fdba605d87bfe99b5cbf3f410c735ba25cec07ca422452391468b37cc8eee88babc91a219ac192c3f8e39e95eadc5aa482a2e25fea78edfcc7c50733f5623716b48d0ed1bfe518f639cc05ab83785d830b6a6403352833ccb19d6fe5bed1dc64871eda92baab4e21226d0d1fa44e5dc9169a77d167245b8aa2e21c3f49e7084be82ae74b4de16bb6959543418e9c8a8c0658977bb6558e95cfaa334e82070e00a7f6187e10520b65721d1132d0450a2fa33cdb17347491c1d9837317a2089093cfa14ff4a75b64685fa39c8a3f4e262cfc0775168720410a6be3708114353ffbf01ef0e0de2fafe17e7f107c19ad995eac6e0c5476f91fb38a2cb371297a00b64ce42ec1cacb71f5ce6cd863c3611b909da2357e618a17fc2f3168948eb5d9699338daeceeed9bb53640491a9151284804605b27f47da062eb2c5733d2b8b9b84b60f5ccba0a2328aa386dd2b213c9a5b3c52a9bf6d91360921e8ad9c9b64d276079847d0e04c83ad05f28a0e6a8ebbd54f6621d5e60e28a874e30c77516574dae10f3a229036daf4ead22d909a4195b424dbeca64b3bef42cc06128b438e3b7f51fcfb7d08df03d02f7d4115760b4ec5bf32bee694d7227ef4551cb229d167ce3a01fde164358d5cc010ba04d54580d58197b5888313710253fbeb8778e4537da0b0ba69c76108c436289cff6bf2246fae9417121abd22bfd802114534a31c45b8bf500c3d98e4fb7d774f07d4e3f00ef2c1a5bc626560352538b07045b55e0e9fb2eb363e110975c7a85369a793feec1414f6a3f6839aedd90c78b199d7837cb290e9e2094a897fc5 0 0 0)
def q42 : List Nat := eval% seedRows 256 0 v42 []
def v43 := (bytes 991 0x4931469d3ef2b6ee7df85515863dec819c443490fd4815134abfc91988797e5ad1711ead1e0cd692c2c687f0f08532b583db25434bf9756152ecbf6c8d6dd458ab136c786b52b8a88aa5c3172fb306f9b00d60878a84166483b8103e6df1ee48b2c97bad4c59fcd7f03a2e5d5ccd466c2243b7828848aacd3189abe49b121a608f6e067a9c6d4e8841012c09541b4f079dfd51c16f94f9e86f9411976d4b9ce701ffce28d22636bc1b7b53c9c62fc02fb7b7b4f49091fa0f3fcf51991acc368da5170d39c68c62d03bc2fe669fae227e31e802609d17c503fa4170ac39c09f7966b310f2135bc6177e511c4970887d89976ca574dd257f39c4a92d118dfe391a50c22a935003eb12559a79c904dc1c04e470dc8676b8fa30d29d112e843f918c7b1d5f7d31748390b1be2fd185f177f3c670df40137f897083c0c8967858439d7702f4368b78a8ce5f9c6c697eb6fde3e27e8792e7e392d925da23919e14dcc63c67a81eddef27f98664476fa5787c64af4aa69f232f960fad75ef9e762bc8db609bdb82589b1356aa86293fbc34aa4497aa7e535cbe6b58225269d95c7ad6d10c08ba2c9135524377e96ccdc23607a0490f5899750534523a29370a6c66916e065918ccc10c0e4572f592170d497da7f861d579c4bf6a8a3e622c5e6d9074885495e9c7b5ad432bd2acd3af3ecc0481953f71e95101232967a08e503df7b22a28010236cb305c232e8507354657de9b9d1795950cf49f4f8988c93e4f0ca028a6abd6869e104438509875b852086db00267671d47e53cf1b3cb0bc1f466f809dec1e6bc0688443278ede99522fe968e93721941798d1bb796a062a280419fa3e49e47f9f0ed404268062ec5c8ff71b7bb07f52786f7f7507ab935ef32a97b709afcd408396af4d13c5efd78dbb438ea598c99c194cf14bd83ca860d170c9737276f852854e24d3125e2daf9723ab6649680208f0880abc7985534c0f3f792867a809f0c0b1449ecb1de15bddfdd406175dd196ab45285fc7dfa82afa77ccce0c7cc2f4dd4014185f32a10416d9d189db822ac9281f6086ca31ee1f44ee66010c56c999abd40e00c4900b792f93879256ec2ea0372cafcc6ba4a74e9860005315ed81553996d1b4e4f4c317a39f9747782d0fe08bb4b0e2f69fd5fb9a889110ce0769078f9835f7176203f2fc523186dfd2cd8aa8156f340255b4ff890697ed0b3dce61e12f3e07b7193a59e55b7c5 0 0 0)
def q43 : List Nat := eval% seedRows 256 0 v43 []
def v44 := (bytes 1012 0x23b6b66e0ce5aa82e1b22ebd4df1f9148374d6ebefecf41f74a0e8ea0969b6ffe2a93b236f177c2bf790eeb663e178a74ac6432c656e119d67a241b4045352510349df636a37f5defd42fcf2d6427a18cdeeb4dc9cbd30245e448569060ceaa77535093dd50af4e9fe3d3db3d5d1b6a9353800e60ed275c2bd75f2eff69880b63269b7ecc21af50b119686a0df8cb0e0ad5ab1e7664fc304effcda8e939219469c6992b928a586c7e64dda9dca6eeae79826b15b55276a76e2e7d58c677c57a24e29803c3e7a1a70cbc497ba659388461c141342f47bd6acb1f0f44bef26c79e4c87e24f03893acaa001728943cbbc8cff650235c8e0e323c791753a603daed8364e62cd75a24b901826f7ed244a74c6a814518cdb185e33d814db70e866bddb8c31b8e15ce4403d5126ccec0517cd9aaa0aa068e218c94677d023b9614b4cc79e2700fc5bed4ff3b92fa67c191252ef5aea0e008d95179b2f9b66f50aa28a169b6d94d78c0d3ba4f22b995eed857ac699327dc18b8b7ec345a1744b9ad3508aabdceb19bd421d24fdc988493ef9605dc54a6c0b3fdc304fe977316a361b6fee71b4d71d6e9dc007348d81e8639b8e87bc923a43fefce8862074824744ede323ebf46e87813304542e48c87e4eac8117b566af64efb9940e19878d43d7b44253f884e25f22bc1cc774a142d6b6a4cc3ca0c2ff6e166fdaafba95726949995db3dadc1d812077fbe22ad876fb9884084b1db58e4b3dc213612f5b33341f749cfcd370bc3487afe77cd23a95ab46b61590f9a44bed0c10cc460abfef1febdd8aee33a4b0f890ff75c5b76a207a0089f25836e1ee847280ee3142ca28339ae0a69c01b96203d5551f1ef65c3c148719e0c0c013a91cc68b552be4cc97c6561f84863ea22d3a48aa1daf634ce2c48b6ccc411deb6f2cf29a0c4943ca2fa77d7a4838673a45dbaaf140a96aa487509146c7bccc222dcdc7671035333397009e6128b449bfbae7b839cdd4e53902fdf1ba3fbd4e4349e69725f1fcaea564779e7dbe4dc01c977b4027848896a56624aa895497e8d6eb8a3e58a8f8b0d58976efed5fdbdb1e53813d3ed6dbcba1eb87a70c14549a3fb3b5464b1382ae0318c8f929f6b73a46938b480ea0edca9a52ff8afef877e8349bf0ae7ea59f543bee3c89d580d3da823f72f61aeaa92c514fe321fa3ffbff447c13f345a83080c2130739127e41d0f3088fdaa81f252484e4b07279d1fb92744aa87fc824c1d87435f6fb3738b2a6 0 0 0)
def q44 : List Nat := eval% seedRows 256 0 v44 []
def v45 := (bytes 1010 0x8148d174ca0fe050c0b515680276194c89afadf43d027805ed99ba36014c569ed44f473750aaa63d39325b8f049f11453efdd02efec98a720dc2bee35898104ee3752596578de41f9a64ce60bf5f000e913897ddb640b1e7548c58cc162cdf7c306a0295366a62d02e199e6c0df77994d6f051a7b19cc17102445405a82b292e231b361f297743387f4f158daf293cb22597e2b617bf7c86ef09c6ca6d36328be1807bb69633fbf0839cd73fbc3981018bbea4b4cca9c2fd9415b82502913e56ff86ee42e11e947e50d2efa2728d94de28088781e81a026328e1074d83d2d5a7d1f537895fa4459c0b1879e1c95a6a618cb3e13949e9be786df7dcec33ae3aa18b08e16d7d5b48df6a3a7c2f837fb599afa3e07ed0896f50dfdac5bab6a5abeb2886dafa86eeeaaae5f757d4c527a41e4ee5d706c8604da2ba6518b1aa40802e32d4173d5d90939d4ebf0f6bf2e876abf2db03d98f1796873882a0b00436ab96623e228d7a88f49a4c7410ae6ea7940cf4b542d984e2199083b64c4639d399e177d6149374a471825e4d04b15fb23b931e8fdb0fa2a82dbd0359067aba79295dc5ec7369bc5b40600536bf5642ce7c4fa3942c6f2238c08598f9c7892dda60138608326c7700b43d0881b03d6311a2036490050c0e3bfa960348e8da41a0f6f97debf87b9153290c88485b86953441bfb5d68dcee7cef6d37b8af627cc28344beec3590109b1cccc986e6aa6e76f1994bd0b37884e3f5f444f785806d2400d5f44df174f403cdbf8bf36b5669879ce9f6a42d03ed595cdae94407886bf48f761b3810ebee44cc80c82ce75894d275617c1a3b0fd0ed77f9949de6c2c97d6c4850e8f031ec120abf06f687d40e60c5fc8728126d268ad9d9892ed3be64e9eacc0eb69e315b4ea961aa8649ba9a9abee067c77db13ee04466271153aaabd09a4821f175738c3ff38b1b64698e30a8f14cf049f484be6666720bd2524cb5425ef4e9bd1a5bd4a224a3ba926e5c96ab0d3dd4f725af89916a0e0b49539bfe950d82196ec97c4f8a287ff3cc1d2ee0007049f89fbbc24752129c33904acf446c6bbd177a6bbf9121a26e274cb4c9511f265b87872f9e831989957e70a6163c7b5b8f2f6e7cef5c8a7d976d75f227c69bd1ceb6bf3cb5705bdcb4db0b383ce5352890ee7beeadfded94201cc4db9fcbfbe31acf3d981a49624993c95d6b0529512aa386a06f3711d36c7932e65bb4ba782e9a0a57515930b9e3cacf6fb2d53 0 0 0)
def q45 : List Nat := eval% seedRows 256 0 v45 []
def v46 := (bytes 1040 0xf6510e35e7c744a06e0b7c5f9b06bfda0ea34de448bb86513627e6b0a23ae4c751d737997e7e553d46b2ed7364d686a7f93b069be786adee36e83419c05028c9730e74bb0ae42aebc02fb4d77623b70e80035c17521b777617321125c449866e09ac21825252807905292719a6c82f67744d5e5d750c3aab8d84064fac1ab967cdd087301e6bae1459cf3fca9e26390c6a32ee0b73d1ea2e1a21e7fa78c88a21b3f0bc916f9feb63c10e004d640bc2d63498763950424ca13ed1344c09b51da5b2b9e4a6fed40a11817b37bc16a48dccfc2a44ea665658351fcc38c3e2345b8bdddee7fc65036c20e45cf43fe2de37542ac16908af9bf874d58cf88fa41569a21efff1a44bef2e7ca11b3e42f3768d0f5da148249fe74796cf38f3ea3df100a245d0a277d23a9fc4cba3ea3ca068f5223c1ab8bd082ef8b6a6c5f7bf7b1869fc8f4e35f7306cfdf17254f0a9d0122354e739d1a5a6bda9aad1180b75b09af2a3bab53b5cb9c215a320ea30a3fd81ee398980bc9a1dcee4de183fda05ef941e151ef80e9aca16f1224bd9f4600fb8f1b072921fcc7252edd3416c78fe9bab3a6526b3c720572fa70ec092a4ec113120d775c842d0dcf9de86f011eed36932f6820861fc460fffde9fef825551b4375b2655d6f08124e47fa344358450dcb983b55384fc59669310d4f870273ffe2c305a54432f835f0aaa145cf46c5bfe76432fedec1fe338ee56beadbb011721235711b18c1bb7c9c95af13494bc11e067e721e8dabe77d16291ed17765ba7c8d0ea916c4aea65505971b02dbe42a55af8d1b8b48cce60a9e94e3681d5e184992df2bb7bd5948aa26040020901bb003679b02eaa87a1be10c714db6f07e99d6ed45158ddc430f3b6156b0f17833db49d6501e1d5923e956d55babed0a1a3f7121f8bd8426fc41695f58c84e6d2d4c7c3e84786c417ddca7bb3e69ab93bd2595506587a6be1f3785c4f7757f07a0432dcf64315b6dc46991fa8acd4472bc5c0ce8007e019b53c670044aa0e6253cf4b5609c5b898a17dfefcd885df98518e550428a57f754f9f509d66d8b13b4ad1d0503fc8dc8c17ce72c42178f0adc8da488a46a9834b08e6cf68f7c87d97b7f604b6e038d467efd02553b9ebe8ce26fc8807ac54792aeb8bb65f622bfea165d86ed8743f82bf078bc401f6759dd2d066249ba163abfb141d163434235404d9ea2017bbc8161500500aa3c9d7229a13ba2547cf591bbd39a940f2ba1e38cf1c6a238fcac4197116f7abaaf53081cbea1f 0 0 0)
def q46 : List Nat := eval% seedRows 256 0 v46 []
def v47 := (bytes 1040 0x3baf308bf82947262ddfbeac94235000537415a45d31bbd22039b6858d21c6ff932b35442521ea640db052afa2428e88470a950fcdf96fd92a6c693d0a8f8e49730d7c5e5993046672cfda823db8a6b9d485ffb3f21ea5096ab6d91426d9b8f68de85d3bd9e7f90e78b98fe9923bf107d31b0cbdd4e2450ced1891b13aab819ef52ed7bdede98099b146ae05ec7cecf1a2bdc2266f1ee3dd7d3a9ac0bd698eccbffb269c6fe40148b10b6d17c8df8cf89991b63285a5f4d04d952c8014a8c03dcd5a13694d5730618f7f496e4803e2d6f21113d0cb4d6508479bb293624edfdfe97a5dfd8108ef4aabb2f436f89760fd83ea8f33171e11a44ee49833bca842f3ed8353b5b11d2a02cb65bf61d970ed49cf5303b5b3ab52668ddf220dd7d47a0390b010e0788a8f31333811ac1bf27377ac36757dc253aa7681e2f40dd339c164d1ef9ad6dc08ae4e25664f1f2c424c3139e91c263b86738e4595eeba1e303469493846a5f4acc0f4da78ff7acaef1b8206a018e6c94f39e55cdd8a357f2fb77739504647f7bf6247ae884b98eb0f081feec61857225d6e5631cf0bd908641f75a95c7e0bc58af0b58058a450f90863851a68403f4a45cf3a86bc6bddd1c2afba35c09ad87bfcf76ced3de911feeb9c275c42af1942a68209cc2fb273240fcdd4c2fbfd545dd0b94114dc1a669022702bbdd0b1f96f279d974871601ee1ac08b6a025dc6b11b262b43da8723d49600f6636ce8ba67e9200aceea53005fd87b5fd7c606c6ed39e96df04540e31d814da09b021bd34c7a7b9ba5d41a22dd42067d85f75f87c872a8ebf0456fb4d4d75b388484d10dd6ad8ac6e573ce6b14e8f91957e70625486631222ba74eb7541eb4a20b58c4f8ff9b0c6fa970dbd93d47766b8611131d77d7aaae37f715ae26ebc8c0c43353512705dabcc1a4fe4f63d1a6c77031f5ae3b71eba02b30bbca3d42573c59258fa52be42aa2d4c5ee34e7de9f5effec14af557466ca107e84ba091a5041c1cdac1830ee819d1daa134b3067c97e12ff825a6ad41a2611dd06142ad1f42f110fd3b370c6479c42b66eaffb907067c7a236b93af22aa935cd7e5cacd6aee4234d9eba1047c8008e851f7fd4922f28c1d06a1b88f2c4390fecb01948ea8822cf5f4caa038cb2f4a48ae5854a59ae96aff404cb87941993db4db288bf6ec661d284df77995ac0190e02106102551fcbce96f4df4bcc777d9293cf7c2c5774547ab54e0945d6ed1f9a32ead23643a7a79a8006e287f0754d77f1063199ebd425bc631f99629d6 0 0 0)
def q47 : List Nat := eval% seedRows 256 0 v47 []
def v48 := (bytes 1036 0x1161217e7f70f4193e8c38dc4907295e14be236722432d539b92f88d5949145b50eda52e17bf62387744b7f1e040d1d821985c8428a44114f981950556d1e13a9d5826e75d3dbc3ff62591d5d7a42407e1365ce5ab69a87da01949b89b2997a19d68573a0a0264b51a1cee909607e11b77ac0adcf96dd4cb3cb6e792ebc3b598182e052a7aef3ebe0e03f00536728f86f92798ea7b93e10d33c5179dd6cd7fbabce4151865184dfe0d278c5bf9f389fc24a6062766569f4cac91fea5f0709ed9e918110986edd8e144d0bd6b82339019c8e394e58acc326cc59eba9703391809d9c712c5cf2b160562fa5aed229fc3f8f530b8cc27b0464f663850511c6f362e1e1b2391ac70e0e10af17c9c67833e6aaf62d97ff0c6493b9c645b4ff38fcd8c48e6860264e0645f8dd4c5e73cf03dc87148f883953cc32dfb7194a01213d9d1072070da3510f6b3feb332e86a9890b8acf47b8b1c18555583c3036fc6de9859392193a3efb606909184334315211e3b9a8785f03bd0cf853c93b6956b2c4e365253399d48de4dda9445bd4b35476116dac0d9ad146ccf9a740f4b6cfa9430d5e9341fde8af44525d93825fb6e674f14554d6e142a065a901b8761d17d80d36a912abcf45b87f1b77befc2768ae8ee4a489247909f3c5aba339bf393da98dfcb0f83a4fd7181a1f173f422ae0120dad688228b55e85a408aed4671b11f0ba17bc60aeeb19e67b0f033acc2ea3796b168c8f9645e54c75e01258228624eb36ed7bd4c1f66c2aa431e03572f6c3ace47b76bbb34e71797262160e3a5d527ad59404a21e91de8b533abc7764dc7b2a18cbbe79daa892f1767fe8768eacaaa84284b8ea61128b782a3c0fe1941158d8e445bb90419c13cf5da2b295369323c7f57bf1aa0f2a2af37d97c3be382763cd3d41d9708cbd7d4109b6a06d9687e10a1a8cec8297c40bb9c20725b187841dbd5e2b3bcd09188c96f3e45bfca5c6d9f87fc1ae239c00e5c78ef4d6c7f621d3070f25511398aad8861ca19fb5ba1064b118d86e552805d8554548ff1f0f4820949614b44a0d9ca2ea77f96b4922406ee50ae89af4fdaddbe951348506ec36612cb6fb0db84a2aa32ecfc35004959708f17b74a2b0893d2cbb21a53ca55474634e950275a4643dc8266c8fc1dad1ee9f5b14cf19f3b24b063274287d172382ba7cec86d25dfcfbff3bec9dab6538a9728330eb37fb9ae194d8487d00d24d52d9219d80606af2b40e636379c3d5859fbf0be60b2102a5e3d8ffb5a5b99673b6dcc7717c72c13efef0288d 0 0 0)
def q48 : List Nat := eval% seedRows 256 0 v48 []
def v49 := (bytes 1008 0x2dee854d24deb37872eae9067be821f8a1f727c79088b48c9c1a07f99084301238ffe6c6a53705752656bdea26f7b9de43df607b7ebfd07b2adc64e09ade227b8f970eb5d379cbcca4f805da020047ae87178f1bd5387cf6630f0cecfc8823a073819f00b77518a5cd6dc7a96d7af68944c4f895f1db52cf46c336b38b05dcc6750cb819e66228a9f126fe540a4900974c323cd62c3241251938765824be8c1f0ffac8a3d4691d996c0948a971f4cc93346e8414bdf9f52d7039ab694018ae1e2ec716e4ae74c58da1b457faf588f3fdc5e793ec2f9a9054d366b0797e665faad519b0a7ccc52e66c37094fee1d1a608befb743cfe712420c58b3536313fd9e9117963d1d91054e19175a7c979de8455b43b04672d2e3cebed4b1697ff9d2c156fad51548f335f38a8ba1961ba04eaf4bc7c2f4c5381fe4b8db8dbfef472172d56dbc44fdb5523978f862d09b5aa532e3ffa01f9370ee0c461c0d8156dd2254c7f7f093da885331d06b9b3a9f306d9ea367f8a399b41558a398a51c0d5637866630127803bd4f03975404af15acc874c12f12220e43d454bf0c9dd49aba25e1641518bcc7a32925489f9434b8408f31ee1a8bcd82e03fbdab3dd2928036aac0515d037acb25e7a878e903b1dd5bd7ef7b50dc634cb3ebfe02e4ece89aa542bb56bd6787e7b29025b78d011bc5e5624289cd087b4481510cc0eb8e803ce6f4a7f6f04bb84d57b1aef5ba942e03501dbe3577a85a9b3e6d309565fc19d66aa0f4135e171192751076c96e25cdedd8d0b79a0c6e9e1471126cef606ad19635a99d89979135922f9ed21b9d8967df1a6562f9acd2517352c74d09fcd06fbe05e5ecf58f5b4f185b83b2f04915076acf82c6adb5c741634573c0f15b1f1ec70c5df36dae5f582080e983c2e8dec2d8cc9dd34d2936b957c2547bf0ccb01d198d14d16839cc0fa9e56c374506c46e7fc336d60b4bcfffd26092eb422b68f86e0867d8ff82a9c09402be3d3573f7d58f23c40791372e18805403928bcac0f9c0acc008ab1bff93f15edcd8f7a7bf50fc6f5648fce01fdb0f43b3b6dfb4ef8cacfcd5f3fe689e9b52311c18f6071cf1591c1ebe873fea3771939451e60d40cbca1e6c9c37cf4d23ceb188185e961a144b86b45ef6c18f464aed6d79e8e61d59ce6208c049f431d017cdd804b630464d682b2d86b07de3a12fee4daab8bbfa1bab73eb5b5d90c38c7c63db2bddd1f46284ce1b21bf8ca62045203bd0e8e9b372f0f6b0fdf9ae4ffdef965f95a 0 0 0)
def q49 : List Nat := eval% seedRows 256 0 v49 []
def v50 := (bytes 1046 0x47adb79617cd429849357a00080c96e44537adb3f80dec934f333d17cbdf31475545cc8fe366c89d1a9bf2c29b468d949b8c5f8f59eb583bb000e611d72efb481f10d9ff854e4e5345e490f8541429c633a1c0fbc7a0611f9c73f4166f3908b73b8cb18c5e6d31b0d6fd256c9bc065e2aa057d047381003fcc9f5f93ba2efb77242430fadee374599b37adefd742a922cef0a784ddeff180864d7e42a69ce625985100ba86513354fd5d0d72cc44ad421fd4c57d46975103ba23011eb532865610c042c9a33e14931cedd0a35c1300cf6ba1a07bcbd1fe0e91437c7eebc5a68326d07da8811142dd093a37798ef6b9d59b372373415746a522fcd49398fdd4bd71cbdba06878e5ca919b0a3b99b492e84316cb476e282bf4d547368d3ba15b5f69f622c42beb2566c16396bb91705bc9c7febf0e2f0a606c84d3fe2197b784c04ae1b8a86877b14ec97206fa9c26b44daf89166e9721a067d675c31fbb5ee54b5bb119cca957ebf52b4b99cfaa82be82260cc6419c3cbf91b58e61dbe14da4720ab96b94f46775453ea90ab3beea09280b7bc87b651b7fd87452523d637bee9b2d2888aa3b5092a5feb8577a6799b352950293f77e50937cce368c2bebef1a74aa7d160a201cf315ac1a27b42bad294dc2006e2b179d2a0c3fde5f6b349e32e4713e038bd2f73b9b0ee2a11f54160e3ef4bd07cd4de78be7bc99909798e2273816d2626b58cfe32ce01b75fc8bc9ddd1f67123c9e173d07750fe6cd562add2eb89ffb124b8071990026b7e697007412150bac73746e4cf5b97e88f431752b891ee3f611651821b996be1fd338daa69fcb42c4988f91b346b7ec103bb1f6dd8ed8d228abe89dd723381f9a6ce45a0884a83625abf0f56029bccfba99072a6447a20054434ebc035dc25a9cd676c67ca2ad94056387a099ca6fd585dff77d888d955f9ca35e0406d763d8d82aaccb28711b7f501f9b79db6b319417aa3beaa42fcfcb804f016faefb4ad3c894e865d754088825cefb3e15694ac43b60903047c1143f087634b2bcf0655472d465bdb1f92ae25205c5d0f1a1033c63dcd7c26e37c31e8686fc453befe0f7172ce640ffc13957008916c96d81f885d5511c19c49a9444b7b3ef5a62e6c8104c42a586eda65ddfc48a2ece38ac851b8cce75bac8de70e8a8da5ab8043d3c65bb877b32ceab91f4478127ed81621ce2c1e941fb528c1e43b76ee4509c4fbfc2bb6df3302a069d84498d6b1d89e650343b8ca20b2b92a8337b74bfca76aaaf120c35f3978bf87d640321f 0 0 0)
def q50 : List Nat := eval% seedRows 256 0 v50 []
def v51 := (bytes 1042 0x87321e9a9ee13c04edb1da82d67fbc044239ed8b3f0e849608162c3f57a1f1a537169ff07e9870569c7705ae0c3d27312aca37364f9e0409a4df493a0c7fa50b87a61c4597c3761df95271d2a3bef55f6957cc2d2797b73509be69d4233ba34178af07dac07039464607f5eebed088432bad3902c2ce10e8b8fd372cfe8f4a8e40420f622695d125ef1ed3b6eef864f04525f1db7e75ce6cc6e1a23282677ab9bd8b19422b931d67e6fe3c39ff83d4aa65508bde3f987fa1c0ba6ad553246bbec84d6433caaac1b918d28aca3ed0ee371666421f089b634e65f4898e484082e4f859b51ca8aad0d4b618376770aecad0db0544dff040226d0e27cf52081831c201d59de5640ca02c43ecc75714cafbc15bae317ded3d668d3f3eeafff2fd7282ef6857b50c2c32b7a3e7608c5d1f43133e52e6bfd88d8a15cb3899cfe295cba4cd446e022a1cda616b19b18ed28d31b0417154bbefb5796caab8cb113ae6ba67bed1683f9b0e63d16e8860b52a52e4f30d02df51f06cb57dd102d8ae8cc5070c512bd5e9ee9e25ed7d227a5b16a91b9eab538cf2094e8e97fefac5177e8d84579c42546b305f685d57dc85c90ae058a58237befcedf5f52a1ce80f8b34684e1d2d3f7a27fb0551495ba313127d97838a17523444c78f45c4ec98cb4abf9beb10756325b644842a77d2b48f34d2dc5aceb36f175f5314fdae10cc8054dab26e9b048930a0b26e6516720542e75fd23cd9e14433d9209f0e70dd4a03e7e032acc92ac7e10c68415374547652b6e53ed68aaa4db9fd98da5fe2e067e5ee2d082c336aeb4ace22ba0a9570b68f5ab34709fab7a21689081781eb396f566ef84dae82c42fbbc9c6103c534521785559838c92bda499e888afa49e23969c11589c9e5968e6209dc287088d75d48d4482dc8125a9f0d3a8cf7e9c03401af3cb6ff3f47ea2496882e15f5b63d5c11d7ffa171b62ab3f534fe49bd2ac3de239e2c40a7dac96f5bf97e1542283a138d639384e44f010cf9ba29825fa2e3180c25df8d460989a68fa48fb98da4568866ba7557ac2a5c6d1e74c23e9ec4519763ba8b39d7daaf7aed5d42946895f3568577223dde5f5e266b6fe7c895f66247d14082cff45a977c15a01ecd776637a468e2145e5d31dbceee851c8e1ba31cfbd510f6b03ab40cf4320ab48966230d1560fb392c3db1871184c291c2411b0dc7cf8c1f05d4e7162b3987d0ab16adc16b885fcceaa2c332f996396090ddbed7c4564f4156bac9275e3fa7dc2a1131bd3cdf9e0c9abb7861588bcd322cef1f43162f6a214cba967a3dcd0417 0 0 0)
def q51 : List Nat := eval% seedRows 256 0 v51 []
def v52 := (bytes 1071 0x12956e48da239b11b245ebe17aff8dc7cdc2f82749348c37224c7404c072e3d0a1f33db3eea652c6316e77752660ee6ae39e728d95dec46889a92a5e36a72ed73fd215d33fe176bba61d53c534f6816d6c88c8151c92e98343d66892c32207c9042501a63c7c949ee8cded3f943dbca2c38bf47241893cede7cb076466feebf43e788422df680c5036f1cf44c9b1774876801458e2635f6e3af352ff40608882b4593786afe666d141dbd37be9acd9e357958b8417138e72b7647107b6d233337bd89a60a77882ca0c37b40527f6e5e5f81eeb5b8e4d8c742db3af38be9e0c7040b59e73d9afb08cc95e1ba85fc0921472938f3636aea959e9e7bed7aec774b055118c3f7ec5a41431bd86e6f3a16cf64b2c01928daa0ee7284e94da6cd2d96f99654424045627a5588eca54d5839e47b5a62796b1afce99e27c9b26231edac720f1009036507e212f26d2f73e7c3ff82d093a43d2fe41501cf5dffd8084a18ee0ff68f831d3326a6de44ebbd07807ccdc35b27755ea03ff3a7d82733ce354b0785d18377df5492d296f58e766452e6b67c27291f97f97f673effff7743bc622379b170ad6c6e250a29680b0d6422cd479b8cc30d56fb422491e5f824b27b79d5c0686e8822fce35ab672097e44044f760cf89228ab26c12c45b19db2296b16a898ecf7fc86cc78cb60943a01bdaa44363c3e021e991d82b9a748ba1c943faf6e8da4177fb358aa6f8f7a0443ea891dbf79aeefc778f569238f720cd09003d9abcb075695d9ff95003e7ecf9095dad7cc6bd0879310ef5929af351edfa5b535d15e5905614364abe6a76304a6dda7f06155e9353de1ab34d71d19de44d912c4d541c9ad9feabeb4af5102bd9978704f9880cc6997f50f9b2488a4480d7c099fdbd3e7cdd1426a06b22f0187113a172b9a6dbbfc5d17c18054cdabdeb51290a5e9232df7910abc121559b87a29332dc100fd4c6ffe8a534a41d40ee9510f1583b07606eaaec9bfac62a7f6aa6ab7e77fdd3212787fc2ebad70975557c238a9f6bd6ecdb68b5080ad4ec4315682b8e7864c8547e71857dd354032288336d4bdfc4ef51aeea82fd4e31513905dfcb86c9367044d7f680a1fa97637ee45f945b247f5684caa51a4e52fa21b0c5b461bdb5f3d1982be2936c6ca9d3ce743023c7c72bd6b2ba9c297cfe96cad02d2bccd41472b49f7b205d2e572a937ed464cf81b55dd19ef1a3f002f1ba4baec0b08f1a88069c093805f4c15bbe0753aeff805b03183907b580e821a951ee00cc9cb40fe941c4487dc10ff78e0d77c432c67ddf47a09af3009684bec5897cd56a201bc778f6e 0 0 0)
def q52 : List Nat := eval% seedRows 256 0 v52 []
def v53 := (bytes 1098 0x48d0aa595dfb9011587aa9367b0938445cdea4a5663f12e1b8abba7bec328eb482cd3acb141626aab825c43ee1ab750596a2a49647615ff3ce05e7ed5d4d009ef64db8647c2e44b639f435e57b979a3c7ffa7ba18986e0272fe8fd3358e340e724cce5fec05510b5df4357545dfb8594563ee6a90b89ffaa7ead198f411bf4d0d1bb0cd891a7cc88dafdb033c62aa6c4229b787bc0885898ec3a9647445136edf538e62057e858498ba6d6f285b2ffc2624b0f588962cbace7f1bf3c2baaccd423b31975b2e40e4fe0ed73bd2d77f39f338795ca13585ab4f4402f3c922811bcc7c23ec78304289cb14e3bb6abd062386ed07184b4391cecf061b29740a8b798bda1ac7c36677c9abb1cfe64d6b418c24cb52831bda555d46c365b4b6f71ca742f679f2bf6b173eca759fda396d167bc5143652ed8b40e13a3c4368aede5fa6f1113a5c961fac80266ab51bffc60dbeac1bb76ba65cff0e975b55fe50b6da819ce9e2209045996f16c8e519509681fb0225062c046b3b5c53dec7b7b01d06f862c3497fa5f4fe53f35200f289ed7e7cc91e468bf91780f0181c977468c785b985667a676307dbf579d0c3f4d292001b6f16cb01d6a5449f97056aa96a3690127ed7a68ced8ae5be5317f4b629c087585ac60cb30e1a117b36392ffec7e4791e687e72720fa6ee987d8e30f02cb312acd6dafc048e6f148ca1ad3205543cfdb611ed023291b1efe78f0b096ff168e54b4e4e7fc88d324c67ca0cb15b89efb5996909c9517571cc797cbf78e61ef619ef41b4cc996f78df956482e4fe84264eab969233e198cbab6bf6a9a10539c66b7b32cfd23daa3a59964e67b48579447e2be0eabea58de8162e877f69e59a0827501c30afc0ed051d5b9c3dd53e19cf37f79a03ce88eecd8cc728afecf9da65c420c3d5162fa2c24576eb6e4698f4110d0ad240bdb79784ea8b81117f034483690987819b2698a63d3593574105cc2289b572cfb653a0c5948cd4412beea171a1eea96a233e8e70565d44a330176252b7f734657de3a65ea50461061be8458132f7a59f36e691d3f43f1c8983f875f78217faf011460134a1c91c19365636741306b9c009b77f11251ef57aba5fa9a9b77d73fed11c83d655c8dbb034cc1b44928fc6f827a1a60fdbbea6bb391655cba04811c30b126069e0be5ad30f07c79556f54afa0b61a8235c8a8b924fe7dd3b9c9f023e04405b527badf368f27ff51e38f9e2a87d2a966029bdb398a722a68aa1107911a0cf9c3a79cdbe6743e45c6d7d1cfe3cd53a807c8ee4fb811547a0d0fa4c1c4bc4c063c4fce69c04237cf11350ef744ad5ba1c121198e0f213a2fdf002094c5b55ecabd3dc4f650842036d9541c57e7a3a 0 0 0)
def q53 : List Nat := eval% seedRows 256 0 v53 []
def v54 := (bytes 1083 0x57641e0afdf641451ba66e51c84aa82693c1bf419b8aa0ac9586973e5c5ebe40469d42eee4d221f97b61e41bc00c264d99026d3d7ba97631449e871912f5e455b66b4ba719b5f796cdf5b32b2b6ab1994385e78f37a1f1fa12fe7bbac9a3481b8ac8f7d4e1f10fc720bb7a5be0f5a9e366919e08194952555d20812c647de0dd28e1482d6b2fdd929438f75d34727bc7b50e88e3125911a747ae6e14b61fe784c297af198575480a3f4544f7dd5f0646771ebc921a7ad79e69363b23f1fb1ec9838e68cb41b1983ed2fd36bee40c2772363d1460d72c9bc87337bc77ad6890e4c6e7c7241f38f514689db1c7bc1a786c0ee795b85160a7b308cc79f6c2be310a7500057166d1d7104d66e3e1453d7cce67a348e22003dee2ba09a90831f97ea05dafcf126600e54101178f01856dccd93d13c7643e6280d1441ce4ffe4b13e7a08b220d9241efa0d01a5c1a224bdbc18e5dd6a2b9d7f443fc6b80fd6f670a50c9ca3e547541f8f531560670cdca334a7aa13765866011066e5d87da4949d34adf69c8dd753d108eb7c6e171b78f205b2d39133e970c86d5bb409e20325ba5fe8f0558656f09427146fda6290304531e653aeeffab75bc2ee744577b042b19c9fa158c39da146c5c55394e9a163f3573f42a6d483ce88b9d3c5f90c84e07f04de84f01801141e76a7af06038041f14f8ba044069347a342bd96e21826a8903141ca858ac51bed4ac4fdd163e436b752b75b7335296fb9d12213b784cc798ecf30cf4d0f188a14d29efe67ebd6d60b400cf664e1492800f36b3c8fc706067f1f8c3e43cbc9abe0dec5162aea7a4680b0e710a50a2009f9705b331f8106dad853f56e73fd383cc6c75debd5e74758170c876d7d94101ac71967c3de2e0d08b93103ba44c54a08e5929064aea2e0f7e931b5a1d4a76532dff5b796315999d916af88bfe6172960b6917e91397b86804db1aa2df9fc5fbce2c491848b786001295ed8f30f6b6b43a582bce350871d548bf42e3fb67c717caad1ac81ab039008efcc92c5918bdb39e4b1ba1aa4fa13ce88c6b8d055dca33cc8ccd7d0e045d28cc76a6da97613a4933a123ab368af153984bc1ab0ec3f41cb2a7f974789bdacca9eab2e1d03c995b3cb799d3a157f4d553ac5c7660c50824b855d87ba61a133d2eacc88b6f1aabb131c71ab37e50eaa33fbbf8bafbdf6accc7a679fb6b0c9b332b80784d30ef5b61a628f884c6c0369f7a01ddd7cea29e8b6f1325b3080f5d1c54102849bc8915eb6719c498c7da7e82a1d9266cac33220f67a9ee281775665d8e46b5218248753157329c46c11f0f5ca6bed91013977c060523a9f32ca 0 0 0)
def q54 : List Nat := eval% seedRows 256 0 v54 []
def v55 := (bytes 1070 0x18024fa1e1a73c9578cf141c560db7bb66bf82ca541d6161d4a72d0c99e73182f4bcbdac9c229e05cda3f91d9ed8d60cc496d73bc27ad1ffc7786420d61ff13a648e73678e57641af000ba13d00204180dda6a0e2db00c1682bf8fd31fd95fbfc6205a9b680e466c6a2baeb4ee406080225553c9fe4efdf375f16e5390a3705da0be23d1d00d898f31773a786c23297ef3cecc58530ef683bbf14c11b034c1e84300d5c38232170e73edbadb052d5f02105818186ca5757279dffbae39f732ea650769eede53c022e3908f32cd7c0808a9faaa09251b727e2c194f3df3f58144f82dbad58b9dcf432efc0e952f3db306cbc9b4edf82bdac8147fa144efcc51ccba693be9f1e36955efc15d132c0f46fe2bf50ace6a7ae23dbf81f67e0517823d9b89cc5c600d097fe89ec721ad5e940c1933e0cb5c4ed310c47145d50b6f0c3625de201aa3b4ed12298f7d00885a59ff78e6a7d6536b298dc0a5f7f738d468170906f489fde9b14f80b844783a4e081dfadbf0e037d1a22398545614d3bf4b7e3d2743f1b7438daac5129e42ce209f6d0396407c0a5872f5fa3cdc4fca9075a1b3ded314303e851a2f438fb3cbdd09f91101e5c1c94f36ec508484513ab59752904b51848ff4b7c64d82961cbe4baa8f7e0651913111473afe14530728786d33caff5149e2a67cfff2e4d4da012172fe357d330a27245376ac96e52d9aad74aef8bca067543228c4fe24173ac302f92064a19876c3314d276895eb1a0c153d5771682777b868eb72e2a87f41800d0ceb834a711f5fc78d1aeb2893f1659f01bcc085bedfda088139bd14725d5086ea5841446062796b023b53a0203b7c1d63f493e0364c7d1465db43cf946da0ca2439f67209f9e36098110838ae186a9167a82faaf54d0a2cf96dbbceea43db316cde89012353e41b3d3267c11ba15998ba0f7278cd30039a078fbe71080ecc8c96fb7c7d9ebb607f87374bcd46eecbcb94fdee90468b2116c28d8a8124794998f67123c877a4837ade985f5df97374c7fed99f1b373d5abbdf175802355f7fed6acd15c0b2c89e715e2789923158048151b0d3e8ab555e031ee3466102bd95346a9483d3e75ecb6583b9c26ee835a4242b3d8c5cb4b844e6e49bb521753c42478d61511782d84e28be92956f400e95d92f0ddfb1eab001882f6d4c5202cd53f5f3c0537aa51b33c813e393ad458d8819ed41bf2b49fa18806427eeefb92591792de6c39b5858fbe1f5b7bdd7b00a15d591ad6a7877a1b42bd8c72bbef8a877fafdd0b303e3548d7ae90f37eee4fdbd3ec9969feb569555dde479efd2df30cfb047ed4bd448f3ffea71098a056dd8994bb 0 0 0)
def q55 : List Nat := eval% seedRows 256 0 v55 []
def v56 := (bytes 1079 0x38da76f0ef91ef5f75a4244474ebdfb0a69030d2ee1e1bd674fc5e036b89711bd7727f7d64d240a0ee343ed3c4477f370b6e1e44c4a2d1b812653579ef7c23cd3a86ab1c4962463d67412c6d2f0a2d121f35fdd1ee607284e38aa869a01b65280a8203910578700fdfd6475dd07bc1c781a7f0005bb9c5877cbb735b3b11bb33b39722a19c02413088779d1fa4e51bff51eaec33efe577db41d05eee908e5ed7e92728efb028acdc40d96815e12bff2bb910f461b8e75eaf779d665e361a18beb4750f3bb0270ee83def1a1fe79036964d4cfe82fb2b47db00e51c885d7c8ac921bf66431b5399035e1c07d8be09fd053771406095c99f731e1bb49ec9c12bf4d109c7021d362a8e16b79bb9948dd949938be6227bdbbb081b3bbb546fa9e2b607a02300f8ca6a0b76ef79a02fc21fa26bc8c969100fd8b624dba1b11b7090e0cdb98cee1e02c7dc655794de822cf0a703a3056e59e4078d4d641e0985ce4c30444d0267d23e9a0c4d301b95dee3182477d70784a9af7c6aedf2bc81f5d138c64de3d33d03e77eff76d66b00e53651d695d89681b1b85578882ad4b5279a1e6facad6e6c374a1c3a52a409ad412aed0b44e54fe1f01956a309b1bb46388f587d1dffea805b2ad10863758da5875f868a4ed6df513b53b7904f0e9f464e460107aa3ddda0c0f49e4aa89e8a8539dad907d28bcf676477e48b4410f6255198e70e5d2470417ceac9365c185193cd2550d1e40bae735c82018111737d8c55687536953e4c08b3dc1cb76e6d0754cbc3ad100e7f8568d6462410527f34fe8557ec6d39df6d0f33b3015ce46711db3dfe08628ad03128b6a7e8be7b6adf8f9d295adf71660fc749c8f7752fb64f648b0770d94ba56dbdb44b1398a72d4bece3bd2249da45644eafc1ec52b16e4316fe1b2d7f5626003854c2f8905bd9bc3ddcf1d4062a4e741b7135186fd3d2df75c599eb0275f67c01ef825437e8c4be9002641d27808c448a1c55fc11f54140b03b1e82f367c24b1b9dd3c3fc89bba1f2e67e7af39f6bdcd73a1b66b7ca5c67001d4b30fd8302258960583c62c4bdf042bdcab7db9e3e1100132ccbaaeba0f773566b631ff6ba22907b6c31c5b0805e14c096e7fa13726088073d28e14c89dffdfa4c791634bdb1147262e720c6234166c4530e67670c4f688a409042a46547539cf9aab4ddee9477a36f60fc48ebc3889cafcdd072b4ed30a65cd200fa60e40db9e8db2fae4f23ddd04bba8e9e531dad39857bcbddcf3151392c873dfcd9f8421597011a5a8a8b8206123adf4b67b7e03a007a2b91825a4cf55fc3b6c6e25666102b752ff0e5ff3256 0 0 0)
def q56 : List Nat := eval% seedRows 256 0 v56 []
def v57 := (bytes 1084 0x204e1b03f6fdc3b347321b03f0e92556c81b266f096f925a059a033be5a529cccc793e4a2bce4dba1e1321c1dc655a7de75403d3ce58fbf349ee5a74d241028ed3a04cb7fe4c006b07a680d23f63533c29506b0536fd1d4fd8e4b1d126a7c3ae5535c7c74205724d45a5729d734256ac793a9c77e229b33ecc7c1db9d4385c172224fdcd80e9e1194593550c15b68c68df01e36dd5abd0880b929757cebb438e53077f01c0e59f9f1b55f0ebdf4881d70c08c996c6a8f07015a5dfac197d1c1bcfb8dedb33b64c5b8377838ea9b59f68eecb5c21718dee3914cbd11c4d71b6d5fd29edff4c60b2b5c8ff05a5412d0d5b6cc9bac288bb5bd501555cf01ccf443912317eb0f9bf263f6bbc9997d9da2f9907f712a97679424713519f7aa90dd3c56955d63f467f50be1dbe9a112c95044af8ca4fb234ee4ba0430c9044e7bd4280f41da2bd1ec8ba773e639a23596a57398c7924c91e4cd4282d809538933baa1edc3ae17e7e3859a87617a8e74eca837c17d9be5e5daa7298e3f7251d2683ffb8acd370e6f485460e76d640ef76583648402329e24f923c72d9eb2d42258d6d1f0a39af0913a8653985f918456bc165143530a2c9f3f944fb9e33b9c7519831dac1435c131603c09c459e74325c11487f62530bb78849bc7309213f22091c9b64382821d2acee886e2b2785a6dded5e174df5d8f4f5625c52e90c94969d7234f821dab5b8fc1387b7679f978d47b2bc6dfe6a905f5ecb71326d8575f3ca91ca881a6eb91421e516820b2ad262c83749c6fff09d5a9b55c61af6b2649738f09b0a0424651f03b238ec181ec6becc61fc4a502537bb3f2c739cae6dabdd85b588c4240e714e9f455f424ea2249cfc5e5a707ac5d89dd0af7ded401a5ed99728663c7259d35016a6ae80b1c48716e0f5e6e79736e0652ac6a9e1ac68ea130a3c443d6d48871de55ffddadb6a0945f3f726d0b4326a791e7d5643ddcbfe9b9260f4fd5884c2eadb968a504d54f3294e1c3c06d8db4f37a37164024854130611c271b0605d43cfd6577fe8d098010eb22c27f24b0c30bbfe8c7302672ef97658489772f5cb6cbe5d3bb1f78a84a334a24de2d0d21d14cb74f9736d3bd4990367814e7efd7f90de0395ee473b33498d32b81d6b812c341e347ab19df73de995d5521fdf0ec818196a77dba53fa292b5b99d3cc3d6961f90e4950e3fe30695977d8a9a8e1e7d12e686b42b9d7ec9cc13b5eaa578e2bd0ef68c139e6cad6494a25d2322553e49fbb0d1490d5888be9c9b2131cf3d86abf0d9c8cedcd72368598964847a3ee0c3585e87c2c10d3e8b41d61c50d816e7db67db2010ba03551e2411e130bcd6e4b5a12fe5 0 0 0)
def q57 : List Nat := eval% seedRows 256 0 v57 []
def v58 := (bytes 1068 0xfeb45f9096b618c4b39c406ef7dc1183b276eef8c0b2ecdc2277b675bb5f1de110ea15c4f0875cae1abe44d8239c2d2878ac50bef49e216d1313cb960ac85af39276802abdb05571807126838aa8abaa5e9371b923c1f0cd4fa035e57eed1093905c393f426da8d6f16b0b0be04c48e4bdcebd04b97147967b3d2038af8038fa67388d58e5fc973d11b7891c4e8fe8dbde40554f5074c032896a30f972eb484439ba8f6a59043812a0443d0be43e65688a5a650a8d45c7462ffd374c1432d01e9315182ee59e5991fb1e13f758ed0b919f221a79384b0da440f47c0f59b1dc7c963567237e0956f890c795286cadfb57eba17823377045e8a87c1980b3b4939d93c6ba497465bd33d1fab1e28014c2e30c770db3803f4c7598ec8eeb332331257fbb236b3f04afcf3153afbcee34fada4b281a8ac01cd985c7205398ced4b787ee4c55f95de94177b81277a596e49beb74bc07f2df1b3edd3047b82d52d3b3f412327d972658be82f3ba4bab0d3dff19dd0a0b438b15eba4ec8652f3fc46abccdace1a9cabb8387b5378987f7e2e3ba7668c0672b2986103879bde3a7127d523f0f3f4557e8f5552dceb73dfa853cb23688cb1ea617cb3f8fa029354dc950eda641384dda0dbe8d74ff2b7779f6d92532e28d08f0780edf31cfabc4ef08bf9f58fd218f2857df053a1e95cc6d0c28d2d8d17f1c399b2359e8d5b10a8b8556a754a457871491a46113e49c8bf151f6b55414992290d51062409bcd1f93016f09841cbd03d6a2c9b1741dc4d85a1d9d03b6a63b672282d23efd261c328bca40d17a79fda1b0a059a571d3d21c577ad586f09079d4f82d6f2123da46a12c90cdc0ca434dc89bd9b5b66b18a841e727a4e14507475e91541a6221d270e660894662e1d8c2cd7479b67223af3c7080267acd4793827986b181eec684e2d2dd128853ed165fcb3764832d969f942ddc694b71a50f2ae599e80f5d78a8d96a703e7747514caf704578503e6d8bc980026cc4353434fd949366a4e8b5a8bf6fdef7010765092c3da2cb2df1e88dd896f0cc8d8101652daba42c310427097ffe2e2d1439abae9216dd540ee215ff0fb7393a8d7c0620858b8c3a6cc3256ec46f4712e94b32f8f1ec0b2d5dd795cda60abf1cab26f550c4501b448635a57839f6596ee1c4f1e12a650178b1836c8d7c2ef0e3ac89ee2b994625756de59831fbab4f348229893fa2ec414620b88a0f0a1c1d0a7d0bf17c3015d19ba463c286f8e9329fcb5bf57eb56f7be8733280c22d77a4613a8c56eaf9e0d26d17510b33de6dcf93460ac982076ee883d108798ba41958cd41584bf59ccc66548e17230d 0 0 0)
def q58 : List Nat := eval% seedRows 256 0 v58 []
def v59 := (bytes 1088 0x1099d0747a21ce6fd2fef08f5591b811500249741e7da3ac417b7b36e64c7bbfb6bfb391c4fa7e8ca81795a799241ecc7a533f6b76678bb11e124923fc97f2a91b5885cd5081c09c0135c6b22bd76f21c511f8093f3fc4c58db1106f6c6f08a4d5ef78630b750a1ee6c615ff507b94fc5cb2a9184a70a46e8c601c045a0b8cd500b6e3dd8bd2914bd5a0df71670be4f2090d9feb3af3fb0bad66e4c2eb1090b3bd8b94ad63312a95ce5a9df788f7f03f2cb5e28855939b97435a3d339387b15125d2a2a1026923d93bbd0958297369468940ef3f8e44b36f727570eaebdad5469f551d46864630b7cb80d4f9e5708fe07bb3581f7ff35a34be8269398c020579c049921fe5531af1b96c15d8cbc8f85c02b3e087a48c4855cf2ac96721f637549d6cf9294fcf3160f152fbb8b4f3fa9bee4a18a13675dc83e5624f842e55cdd84773afc7cf91771a672db58d130ea62f6c52c5bff7afeeaf3903aab1d8df9c8be1b2dc0e218feab42413b925682e2ec9f695a061d6256769f0900a99fda6f3ce17cff468570fabb4f42180380391d2514d3c76d620e3e4204f7a60e4854945540a53cfc809fc922bf1a7fbd5b3051ee4ff4104201edd1df3848d043b9d1601daf4010434621c31c31f82c4ff2089d05ae4edeef9cdf58c0ecf4342743db6ab4595d8b70273eb33c835109ab50025d4c8b3994478e12303a253c5b0a1039444c04de5336cdfad357dddc809c57de698d19f81d2357f1242bea5d084eca58d02b62064ed3b589dc6ceb9a161936db3fb68f01705125f1bc018d8d61196c5d5eaffab86617e38a25f251f48254efa911b8a1924625acb83dd8271be357da1b0a1cc284d0108aa2a55f5a0d3c976c4c4ddd5b05f311150c31e28ef8cdaa255b53d9a48b59a9c385491ae559e339011d77d15331dce2a0d5d801106bd411219a8fe4957c144ed697bddd574655764a0fb5262fb68655711ed15e8963881b1f43b0a60094586ae7def02ddf3bfe8fdc7a7e1525131f5f8282992a2f984755936c648e1a9d3e47f8e45526635d3f64e41b0d5c4ffac53a74442dc72d6185ebe07227918982efbbfd0204fa410ba824bfcfab94af77aeab6dcfe4526ebc73f7f63cdb0203c7151cb084a5ff1ca9d68e94b1e3f90875ff1286ce8164e96f72f63b2ee6a1cc2e0ace565b559e957c107b7f37b368f6c659a008e386e7ad912680188ddcb7401a126695d3172d7e850f9f9f9802fee84854b1c096c17c77ebaed683df2dd92eee62c22580b890964016ba54475206a0b084fa3ccb12daf6016c1ef57e1c6981b8f0cf173d746bdf9b16f9f2c01f5ca82015fa3e8d017d9c8519e7e0a23b8031ed86f9bbf343a016052af443c32e6 0 0 0)
def q59 : List Nat := eval% seedRows 256 0 v59 []
def v60 := (bytes 1086 0x2cd9a3b6309e8ef8fb3486d6ea61cb8f27939d77e717ae32d7f89ccbd3844638f238e78b268552d555599e6f49fe019c329d96543aee93409965ca243fa46afbeaae64dc6b3b0dc3299563f04f880067b6a26e9c5fed7b16d9359d731b6efd7aefc15f73522b40b0f8949715e6deb84353924946a02def8e5247118a53242a1c0684c34a3169f86af2095ac837cfc72cb4912bc07102b9971f1a43f54c81ff93e5fe153c881221cff5adbf88d7c21648591b28dc3937557f25dd8b5802b835ff687cb933d2e95915d009f31b3db061378d108ce1d571d33acf1a3b9a1b2e2d755fa1919790c68a0382222f1c6c3bcd45db12bc999849729d1b2a7da7adcb0cd22fac25bbaee8c39fc116f92e68696f91f5212858a1fe23a0fccef18383e92afd05d322ac8e5fccc1ec3571da5cb87245109c70dc393579a151dfbd62fdbded538846157ef97f436d630f2f59d4d35863d1eb3eb32387dad2c1f0b013d8c7afdece6991971f18f0f85dff071549d8e99d33a264135fa9aa688e40654cfff0e44754adb155f9cedc061891a630786f5d5e3dca7d41f394f5b1f7f63b167791bec9bf3b1feab984e5ddca2287c98a6675d5faecbe909f6799c0f279b1670f4f1e6895a7970be57b7be09ede16ac1e34e7c0a44e3708adee6854a262fc045280422b9173281cc96c3fc5cda1f2e136ff85c787b8ec4ca9a96c273bdc4add2b35d7194982aa61011e948205820c21742fae54116fa0880c289adebb4ab96ddb564d22287ea74f600c8613e2dc9a071b56445eaba4881e319dc3a975221bc8264c2ea886521070ebae636a66a73b6464b749ed41ba0ad3b0dc8720bd056c4e71430a7972d4ac8cf0f7714f1cf6982a0d5836387fbbc27449fe5e3d387607bbfce6732737a28fbefe9ca42d27c05f29eb75414df48745c55b32eb6a24bc8c765573a56bfdedc459d37c7a1e1b66c77610162861bd5d5c6639bf37bce452df291d37d1dafc0835ab45cff2d088e2fa51961646d0b1929c57bb8b48e9133354b5140d43e5a60d5a844097ff3f98513c68b1bbe6fe55417dbccdbf1cd4c15c36a920d480fd3553e56b98ff9d1860d9dc03bebc5ff597048574bc0cf1e875411fa57343d51df60528921dd0acaa434c388c4a0c9886ffd0ce41bfce7f9a6355c6300033378f60b3e55a7c4449d62036998f7308de8fb38dbf399c6a1b4b3f7dd2f4040b46a87800edc899875c9bc1d82a680d4ac6ab5fa20dcbd645ac1b4ee005ef9f644a98c028e385bffbbcf135177e284b226249beef60033c9d1146d347b4e090abce993743ab110c4f276d302c28fb1be576064ea0af65ceefadb944d5879a5dc29f6a0251d25aae4b71065ebd3a4b50e2ca4f3d 0 0 0)
def q60 : List Nat := eval% seedRows 256 0 v60 []
def v61 := (bytes 1099 0x4dc7c81e42159582c4151b8b094ba97cda870549c40dd1186a7e4a84f7cdd94db7f5a01226ee800b52d4f7cf122d357dbb9972ba49d51e1230691dee80cec373cc2f2c200b315cdc5b929c62a0f049512707ad8b90475b3fffc03ffcfc5ec1a872c95ee99636490ee413fb4e72ba34f642ff4ef07ba2b3512975cf930f6154a6078547e0eda90a4df1fca2b575edba9dd965b2e5f43489a9c861eff77502ead4d404038abbb609833a102afc372bc93184b5fb1b8e3648313119094915b8c0e39acce6f26c091af6e26bf76cc4fc2ceb1d82cd5bec9397511c61fdbde872012327a643b46e5175d9c1e078c07c1daf91ab8eacf7368f5392b525dad0e46d41769e1147bd5279407d70f9319a10ab30fb740b0ecb6c478adfa5bc2546d8c623971a8575697f8de5351425f3c82563f23359f4d5d99fa2da3cc939fadc3d23833fa0717164392a7974148ba8f031aad3afefdb5331e787e2af26c9b346866a80f701bead86148df5b60912177dd40358fbe6a91930a4c35b8383695eb6a2c0b174ea39d3b2f3079e875945bd5f5eb511da0350e81c5a794bc47ba3e0dd0b4c7e811fd5c7c9d574bee3372e4f58bb58ce11ded4d59c8ddead6c69e96c4c41fd135c67ef84f416bd678e23588093f3459689516a66d4131d4503b85b63ed7ba8bdc061886be6998f3f0361fe53ba2b03baaf96b412c1882cfc6be06c5ac9863c6f3aed43ca6c0cb737eeb773ece21a75bc70aadc1363bcf7915b2cd49a8341f74bc0082ac24dab2a04b9c493e3e4a0b9e51e114ef3506896a17d677f9e9964f1bf25ab079d442bf0303bf8368ed1b85ae038174af2c6801977a263ea5c2ace699cf9cc9d196f31cbd759db3940405dccd331cd44d6a69ee2420248cb1158c8038009e1023a3b6e01b2709808bc25a1ac8f8ca5559ea06d16657d295a31936eaca35c40d0857f07c1fc06dd1c276e871d1cd9407c02be6d978bb0548528ea619332c95cd2ff1e08caff38d5124dccac092280214236619ded69715a867de25d763574a475ca29833cf06441ed994a6dd4cb2a891fbc60edc6fac2704bfcb218c7dc2a8fbb7279c623a77c4d367bc48dba6c63fe312fb6f645d2f40bf98a3cf6caf2926f9f0014bb1f923e9f1af9aeddc97fd9267cbe27fec4fb2d00f806f7c22da7dde97afff5e642ae67d3391c490e6282ea5ad99c4b2014ac4df00b5d8703afc478d257f52b604afd1b85e6f7a6c65942d47dda872d0552cf08b644058ac1003465d43f6dba2d1acb3aa405bb5aca3e07d144d7f2b999bd6bf5a863033cb3f964ca087c6a263dbfefd11a0b98ca8a335859933a62c305d3a1eb722f1697646ed400fc9a193a265e6b8049ca5892056967688ad640511b2a674cd4a5eea552641 0 0 0)
def q61 : List Nat := eval% seedRows 256 0 v61 []
def v62 := (bytes 1060 0x2da69c2ec7b03836a4e2ac07dd618e1be188f4c47ad3ac7790c86a2e04bdbd220cdca78d55fbe7d1a0586e92573bea567dc00961d30a34d6afd9a93526590e1489e1baaa49d4ea6f88f099ddc1e035dd07825d3fb46865c84d6c19405b54bfb0a8adb964df356900da0748076b97a1e0cb0445abfd1d9986b343e6d5f36e15fcfeeeecba7ef763a245218197bfdbaf3ee9cdbb19271e9ea261a22e71fbec0d679b9b53f6a8e59ee245a139619e666fc1563a85966c99e3e3a20b0f4432121db046dffa52adce7bb5ec3caa81bd42593e2c5e7190434da88decf4bf94def2af8e8afdad0443c37526954ca17a71b6eb2bbfbb793d2133b1a591bdc2c8d5a6a666467894959245a32dc84f694577cd10c6f828e77caa244f0df920e918ac5217400082d20d9fc0b1267a5876c42ca402f94f1159e4045ff5877e3531857dfe433024a1314ee9ab13693ce5fab5f9c1132174f8ea12585d3ab9b115c113e5a94382d45720d6d95dff133fb8451730da2fbb8a8b4f0c0bdf37eb1271d8448d83144cbcbe40d75169c7b3dcdb23889ff849a033ff8b7835682a13f346f547a1d254bc5bb68ad09a8fa3b78c3f4c16c8d3af977b7e39660afa295d0c21eb023bd62c99f03c69178639ad6b86849840d3eb49d18eeec350bec005997352bc15e7cd95be798479e81efb8d3467e0ee5f0b52a4a743234fa27dac32914f70f97ee56a88b6fe2ce6053b4cf72cbc6bd9601391d7a84f6fc352e9c78cc9c0f99a0531835ece7778ec971c7b9343c9c5e62fa3663a7e73c4ba816683fd016b252fcf882135f77494ace70ebbf2643ad52cab0897479b0b0b76f8a0cd46878751bfff291aafb883c7721390ac971ba7fba4914b6d8f33bcb5519e228dae2596b2d2efc8d643f85e9855cc11756d7376e1b4e1fa60e8591bea1b2e846b81f6271ae01e9b385f5b7b34506b01630f6a79a4097ccaff48cf933ec90c484d6c07e764639b0bd69736ece0b5ea5b4fe6cb9f164acfd3fe2e09ef92570b5e66a42f3581117e6ad56c3ee20ac7c034a4ba88e4ae250b85850e6341f4b0e3bc321e296b4ccb9dddea5c81dca730f416beabd9f50352fcf5a898614fbbcb75896b49b5040673160f39422847e60aee7a3ac8813c4d9b14f80b91a6148802b7dddd89d1a20f1b779116edcff7e0670806c7a26491a34b8beb678c2e9221270f6fdb63f486d41960c643bf1d67a216aa83b738da766b00f0cb0c28d599f3ae0a3cbe032ed87c68ff83d5c9d6c30691320712088f926d0ab3c1daea178b4571eff948de8c3c645b84ec786b3acae12e99273e74d635a594f414a602c466ba1f8aee5e0c8e7c51cab82a2 0 0 0)
def q62 : List Nat := eval% seedRows 256 0 v62 []
def v63 := (bytes 1086 0x924a668d7d6c1f7103c0a12a72f96df743756dec6be0454e662bd66192921fd00b90eb46ecd3771e47f7f637b1aebc3029af88fc6652d20115fb03358ed671ff1e1488a6e69ee5bbae22a23648444b378e50f9db03ddf09a7ead48b141608bffddf0dc78e7517ed043cc32c61b7e058cc175b9652339ae96d0cd46966dde2765362867cbc751c9f78eb006a0f41a95bb81389858ea1fc681ff4d75195d529cef60aa1bd9dc0aefc5f061de89e381d4b6993ca59a2c28702561d8b837a67d8054ed890dbeacc71a62fcfd21a55dc00d83c1dbfc24630f4ea9a569ff682d63f962e324f186f4cdc11c67e7fffee9ea8da0df4532f8fda2023001bb472ea2f9eb676a0b57af5e7db368d623df4b04d16bd05feb8c897e880504e161b347880b337c7b6e1fc7d28a6af7fff875700a6996ab5095f2566ec289ee6c6123108a0ed0ae5ef32cfd4de5117a353cab1a969a8aaec36153249d2bed3480f2172df85645ba7ff4248bbd522d2f5dae584568fd073afc7ccd67cc783172168104603ffb84a957d81f330e920662868d0f61ff6f090d78d6c9dadb9adc4ca7fe073936b24cc6c08dd20c065b541aadbb4bdcf60d39d3773ef02ff136674fb7bf82d8e8f132022214764d4e4a4f9647ea4d4b1eb5db20e97b86fa4a3c94c3461191dadc3fa3e71da4a41d2a7bd24d695116e556526c440d01ac9900edabc7e65a1cdebc6dd9116a142255d11046f39334675eaf2df78f5729b727ebd6e5460f4a8ba53e0f74a437261cf1dd917710ab2db4ba6a1f4d407b0635c3ab8634579a64bc3deff373dc19e6c17cdf050d64e772e20632922a10e13e0f7471258364afdfd06b32d19d4cf901d93ca94b0c09ce1766eeba72879eb55840727bd6410751f35b0d466c5a6f438023d16726ded875457b05bfdfc69063f57117bbd57c5bb1cf51423a9f778a85fd61630d0acc284cb64d045004dcbeca77e0374dab5b1b595d1cd8299424de67b1f2d34dff4f2315c859ab90479f9d97e735beb3a735527c797505b8238c8593200e041b710cc5c42c23c30be53a6709938f246efed4eaf7b29b60c575940251836f05810759dde6aaba453e7fc080cc4957b9064849eba5ae75564ba8caecde8e9a763b61fa38b84ac196c2be091d28c5a029562602e8dd256b616ec89a38f97fbd0e8a86feddc09d4028739d5aa5979ab993c82e529e02444cdff1358118e5dd33853c3606f3486b89856b16f32df3ea6c811122805ed8b8de4d8016b677f971f5d1f2d9e8f3085a3fe63cab883f6676b96a4316be875a5a4a62e80418f924bde5fb0b9497351e72469fdfca9bf20a23511a378cbd714b9d9d298768263c36d8d0c66cdebee209e6d00602067c2 0 0 0)
def q63 : List Nat := eval% seedRows 256 0 v63 []
def v64 := (bytes 1103 0x65be30300ab8cc2e722ceec386f42c541e7199935f000ea8aad32fde044e9a2394b0b51d298939a9f0636c30577c0b3e0371736d29f190fabf445483976f280db13f4e3bb1cc57b84f03f357788cc32b7a759e71f4d1200114b7d42bac7270456907cfe019db1996260de2e75ff20dd0814cba54badc0ddb80c39890f11af914201bd48a8d4181a336b8cbd917ab43edf1ba3acfeaf25482e33ef8376de54827af31ce7f91442307c4783c3a2485627adec564903c8e9d012c9405a2a50ec98f6467da6a555edd876570653d6a35bb761801c1c634171e5aea236df8a0d6e6c13fd570d55019c8933e2f6091050a14db1683c30c2a626eea55d4ed8902de84556d6987f8a2a545ec60a5c18557f06abfca7b91e0a85dfdf9bc256b65d2b272b8fac2e7d170954f82a3a83fd6f2d4ab8674b77e17edc0198dad6295d96fdaf8913a769119d9edd05f89c129e77c257c63880ead4de8d711d58376cb84412740595fe78521d3debb06088e4198b03aa663628fe7a71aa393cc76978abb0328e352e8e5d30bda89b34fb171af82f4becd48c5d29f98535d6dd09a19b12e6774e7fb6240298505b0b4860e17cefce6b80b6f4a6bfa7b1a0514436ee2bdb2179be0b99e932414035690045ae06ad54f9a4482aac12137d3eaf9f30ee23b970558d3847ce1d222baa690fc6bb812c1a75743f064a7820b5dd7095f11bf668794bd02caa22277baaa83bc278545b2aabad1ce324be1302bd6d45c6b4f2d42842b0e2da8263ec713ba3e67c81c94ee6cb32d2eadb2ff6984cf5939a6a435f0af6121681cc2b27a4f5977655ceebd545a8b328da4ff73cbfc01af54b890491947a6d88b049d72668c2781fe83919536a2f5b3f2e74819a7e65fcf9399d8d44d34d6fdb295237a619001c2990f6e90dc3958d6e9be8f50a9244b3c069bd298a64e88b6efec896949fd95d5f7c31061b68e7663ffcfcada503183812d64a4c3a2ae0f6393d0370a2cccba0c3f36a08d7876aab003fa74edaceba23212393a767ed2b62e58844ab74525af917536db0a72af30c977b9b6157bf2248dc5eeab19f73af65835a25a9396a937df7fba4af63ae7cdf8982b193bf7ad046716cde71467007eea395d564ae803e62fe015d4685f1e8d92c6394518fab7a623ee556bae905e8ed7903003c16323d7117779efa96cf7a04cb91195b18aae1fdbf045caa612b9ddd47e75bd195b8746a2ec19b32ef03b6de194aa089a17ef79172f8ebcf7a6c1a693a12e178402e4c9501b490cfaa58026b7fc9d6993ddc177ca97850237f1a3f0b6c7600e1aa96f7536fb412ec5175c4276d6f6a6db913a2d61ff65dde128c28338a195c23fcc9e144a3e992b2136174bb92139ef89ff150d9afa07211c81198088cfaaac93b9dc5ea7bb8c4ce41fda5c85f8408b0d2cb 0 0 0)
def q64 : List Nat := eval% seedRows 256 0 v64 []
def v65 := (bytes 1070 0x6b54a70981b1cfdf02bd853313f1c30059576ebbaa7ebd7b8780dbb68ccc2622fe70eaadf9cd08e5c5e6f5c994d38f4bb56cb9fb12d461bf28d1c65af6d3d1a7eab7c834d5fa1ad08aa5d9b5a492bd672f58f67715ba9dd5e28d56a6612186d481220ccb8f87cb8525ac1d58f10c53ad118786a72458371c2520ab361da90803c506ec54ca9ea5aa895bef55e2da7d66a8665e2ab3f592942e1f3a89364793448553868686e67d3cbc34e5801d14357bbf161174ccebd802c4382bde9088f206ecec5e3be6f805a54cc5768f5c3e05f700e927b192caa71b334e868038e0523f66b83a05048012f55ba9729a87b2dc733ee5b2a15c8586aa505b9969901c13f3afec811b482e1fa88eceef6c29c10c12863a39ded02bf5dd33cd1717e42644cfc6e5e5cff25e30d4448686ede457bc81a6bf529a3cc853b4a1841a62ed7e1ce4880f13f3e984f21f24842066563d2b7db18121acb066fdcbe7c09eff793a57771edf13b69f682ffd716f05ac4b58140625e30fe39f32ba57a7c2986dac916915c43cd94fbcb1171e0e70fe9fd3d89bc01bbb851368363a8dd45bfa1de5733f6dbe1edb839007879cd579b45c99a42454f803c839072b9cf48a72496ae0f96a2f7a0cd927555942fabc9ba3c3b70f3683022d6fcfa2ec818459c3181b00067073c867a6150ac75b6666dd9b9f7116157b8c1db8b8f4410bd3eaaf466e83488b15e6a6d5fc6a3059d55b6c9e0bbd98dabd6374058a62e36c726ef741a07c0e11f924c5e2f487eba551409023eb47743f3e4a493315ad98bd6d3c7e1dcafd6828598904ac7daf785557409b7d851356ef823e3dfe56ae0d5412eefffb3a3b984927a3af8ad2c06ab779932ab35c8fde212bfe79e82a19d40f21b23989002d69891d502305cc08185365705f44ac8c1dbe53d42526f9fcab7a51c5b93f1ff6d966ddf8ec28184b842201d803bcb17ca082b802647cefae3d882962abdd21c2f78e727cd27c795fd4c0c2b82cb37dad7a63665945972a9b1cfdfb06b4dd6d63c03512b3011865d00dbb2a66f4e08cd0332337032b753162f69bb47aa21e17fde97692e919d5afd79ec51267cdc08e497b35af8a467363a814068ce9676181a825157fab7d74739aa813eb3def0d125ba8f6beb2770b5fca87e0c10fe3bac9a3bcb67006bc636dfdde8604b947d2a4fa7f8b47d71fb119cb1a07193c083bead2a0475aa1db65041733df0404aa824f0b44c51f02bac7b639c6ccb3434acb8f399336867891d006f444b19ab09f93dc79b8b73e30114a4307242e07998dee842e772a4f4f425badd2fd7d40dbce291799d01071f52cc55f79138f28cb58899112e09ed2f0bd0a656c8f529fd3574c94770bacaf5bdd17d8 0 0 0)
def q65 : List Nat := eval% seedRows 256 0 v65 []
def v66 := (bytes 1090 0x8b0fe440d527c81107df7cae3e72632b387e0995e084724c5e13c85a67260f8f69b8d4b663b81c874bf964da41de664c9036bf5c60b6fd8a8844cccec6dc611daf886beb5fc98a910477a936697aff652ea1bf0c717768ddb7cce0855c49f8b06991caa88f1d48d4a0a21f3ee38dc1c1d84f7636c7338385fb13605ccc3a2299032c81e1eaa122f27c54a4d01e1ac1234ba49f561ec75309d9e3886c814c94c0b7956b55bbc3857dede771727a4fd15945dda00c2aa0bb2c49b5f6e61ca5538a66fbc457f7fb8cff642196e69f581a1aa9e258a6f7a779c6cef446ce294f0f72ef775d0154b2e16bb1287c5bad940a274630d85d95c54f55759f5e5b20f08d9a28d083e69c45ef25e939872dbbf00764a6d5a246086c583707cf5269b0e47ac58a66bc63b11fe5ce9d6a74595ba67363e2c5563b7cd5f9de44e631ca47629514a7756834d3e3081b17a6b75cdcb66fde5989bce187a3c8b7d2e1935435b042fed0988d9679ea804d92853c3c0dc1956299d03ed6aa5360231094be2a80ef5c9d2c74275ffdb97dc442955d342896b6c273b154f9623204ff6a261295f905d82dfe04421c082555b62280fc87898a55e7d502a471f6a916aeb690af5c5236dd687277ef19440e94be8f5f03018c4d0b9f34b475910a8ad8f31b879b176499725291c7aee4d0c79e0a43f506330b4ad037ea7819aff85d632885992c63e9b28e4573591ec1a5226bcea3474388039b67f41ce23338e1e289f5e068b134391c50d755e5f0039eccc387701a14b94644c6569b744f35d8757f6ccc56011fedba3607336a2936d0b16508670862ef3c4fa167056f4b1333b91320306a856ebe660febcbea9cf8b63bacc6448753763e63625c0c377582cd494cae2a555154148aab1c732d936519543dcabf4804e3185368a991b1ae4c8db0194a38e272aa5012c1aa9382c80fdd92d09d58f21d5a0c951bf7afe90813355eb87e7a50f940d47793199fac7320716e9ba53228e821db5ae3fad33c913258e8c7727eacdcbeadc87471037903d0aad935c52874e858cc97456bafad353416059a783dc57f42eed7cdaa9f5e7166a8ee58fe21f7d58dc9444dc54763c1c222901a2af4fc58c623d4e50da57b5527430517e9dd28e28d16259c7c8d87bec7f540c602732de2fe7adb9a6b59748a7d7da03cbd054c9621d48d8ba8cbb6a32f64a0f8f905d4080ebab9d149ba5ca28fefeb61a14380a34b88b34bf4692b6a331472215b28f6964a560a489116a956355a26bb1a22513542ab153d16e1a82d410260d9e1b10d620a82959e15f5cf1f414c8498129d3e487b512b66b8af55d5704a8bbdc8a1b090e8fd67b508b27eadf31459ef1d784362a6a845e308a30d52ca70bbd4d27429af4ec715d620faf924291fb0b0de8323c71ef52fe 0 0 0)
def q66 : List Nat := eval% seedRows 256 0 v66 []
def v67 := (bytes 1123 0x1d0f3cb7430aba89a3ab1d87c5611e96c3202e1a80c3b7018252340008b39faafd308fd3d9d55d781359495832e67a20b8ea4cac4445dc294ed4b332e295a90d073591b367d58af18506d9be43eb0b5c201cec1e2b0a95b47ca1ee15377e221ffef3884712ab73a70c2bef2a7ad42a64c0a6c3ecd3eecb2d55e4c05ac3d56539b2f288ed33b7714abb38c7fd5b0a209aa9d0f658c38c235c3fc03c0777e033c8458e77ef6cb654e8500641ba5f5ed48d293db6eecbf55516e5a3d5fba148c4d047cd2b6857c5db5d6456c2f6b92a6ed4e96a4951a1667401041b9c7d8fe6789048a62879386b2705f6e37ffa39e9c462798bcf358714f29683babc1210fa9f6668744773daec953a68c0c6ba61fff2b74752d9be267f0acc46d01a68effce71ce41b4ae8a4a4e406f25653d2495afbdee41a29ef5556b452c08674474e16e616e125e13aa16ce8a9171fc9124a0c0f490e64f12f88f26af0b4e50af5cd4e744161474e9a56de94b26a8eaa65d8b9989fc7e7f3d76d64f9364a7114db190bfd34620d53108beffd491fea536a52f15eb3776ec56178a26c736e79c626351b977bc7ca53b4aee4f77966c571e92cd1cd1f173c8d87915f7785b03c7371db010003934df2cbda713098f5ff5ad12bdc3948ead3ba3e64ffb0f8a6774ad82875add998c134531bbad1d817ec1f79b3c6350650806f47ebd2f47c95d2205dacb5d48384e2b7da38b3933450345f11d2690044ef9b3a8270eacfa4f3760c4e90e87ba87cee3e6e0a23a641b88f6a70f91ac3a1e2993dff7bf00168445d2c1ed76310f070a8210db9cc8d226b0cc68cea9122319d4ad09a5b15757ce4de18e05bc056bca16f9ff424a6e05d0e5393ace112d58b5d2292f7d8a5ddc2311547bdc26eddc7b6e40af75a37eb9f6fa5d62ccf033f9ec9239e284c707978a1ce94d9fe18254d3c78c03404663811524dd89b6e16fd9a1ad8664075503d6aebba5d54e9070f16657ed2e0d68027c92f2f77e1fc27198a99f7fc2ce4d357567659e16deb3a0a1d956e137646800ab9b50967407a47d42050d01780f52bb9e78d3736e37d2177b86b44f9946288e3ff06fbe8ca95fadecbdec57920e9796248041fa34a4a8af87268fa9faa628ecd99f02b23d0b86ac4ae957603becdd87a0ed107e9612508d97e79684b50d414f4f03df25a2456d5b4f328963addcf40fc695738ccd7884716310fb7abb5aaef44ead864fce29330b67ad905d8d892d8b10aebbbb40bf91e310de1b65dc1368a302fb2d44b7bcdd97f1de8d7028b1df8d2592f0a2183e4770a522460214cd436ffd653539214660af6de4c5dc3ce26dbe64fd55d39d12e6c9957240efa60756102a404b35b7a0fc5a19f1158a25c480261bddc571ce2a2975079a157075eb85d3c670d664f82d3057d99550e9ff5c98e0895be02bc21a4b5baf9c 0 0 0)
def q67 : List Nat := eval% seedRows 256 0 v67 []
def v68 := (bytes 1100 0x12bf670551e4a91e2e74e5320d3466741af87a87010f233b9a5e7cb7fbe9aeffeaa81cdb49ee42ce51fe1c0ebb595e29314fbbb87e7fc4cbab97132a02a73b960e961d580ce359be589d9f941c00285fdf69ba758d91ddf3a34ba81ef0453c57b6f0037072caef99320e7b1c436238ebc205bb26c429809078e355acf575ab397bb7c356eadef1f447cf9c5bcdae0437a6d228f654738b9c593edd4a6c4451ad7de0ca21fef8c56f6a160568aadb43e23468a0e703e830362023886035ac7782ce430a92a11fcbce9c87342c2364f19be05d07421bf3932369a232c294bdde3e0f9086c13c2d50ac0affd13973a6b03a528c5df2ea878464f0ba4263cd837b56a2559303d049448fef8216285a412d9849f5f8f50653bd097a21450c09bfbd95e5554db03d2594363342d3486305a7e99a0370277ec768f11f7ea5b57e923efbf267b68885c96e61fdef86b778dcf207cccd7a40c0ee89f4d9e4101f43e952f0ee04a4685c9648fdab72da44eee5e8a03eb602656d0045e3d15ecf5a7d65d0a2386fb80d652d22ea8ea624708dbbb756477edde7a3b6a8898cd0f40a1e18ff2ae0370f1dda385d5d1da72a2a78c343c704d7f87aa795496fae62fad5543dd054061741ba0bd3b638000c9d83b52759da1cd23f53d9de8ce0410f3664b9bba955cddaa64c06ca4b4b20332894f4fdea99386b41154e338ead572ca1cbb12be69a57de6923f0bad4f718ccf77b7e40ec429892dc0843c501b72b5a59e3e5b48a8e175e98ec91c5fc6b87fc3bb2a1a493715685cbac9e66727b6b8c64f5960ee47147f78a2c18249d1fbc783057713bba1dd32a22a53e43cb028b6ef2f0e24d92236ca84954239d69f679419fd08da2ee4911be730ca18aaff2af5b3789f031d82fda3411210c5aaa4a62f1db9badae09d919126e7d4325d9613275b949a292a49dffe17852cf6f65c133acdc1bd0f6cb45c6dfc0e5973841fc6f7db909c044751b42fd1b39c300b9a972f28bf2419e4ebe08052bb0b89b98cadf86a08915fe37810d66f69e2aa409eb0981096ab876c158cbf4ff22a9c196361ad6a1d443f8ea05f6b9dd029424fc86b2152ca1df4db96a284aaadef9874a0176e81101284044006d1a13814bfda53480904a0757c7298eed273e04b725c3e03787c00a8072c255955887b0c119e66f2fd4083543e2448dee82b9160923e34d6c6f2b3e2b645fbf3e64cb266dac8780e3619ff5a385c059044400b6a17815b85ccbbf1010700ce6af1d03877efe705378e0f44c31356f1d38dbb989a4de32427618daf75d2c8b7c46695cb9739c73147663db1d9fad1c795fe348cab62d7f4f0fbc31f92dd26a78e1fc82adb9c3d4feb80d32b07341b9dd8e4b433be51339c489f22c66da96129c75a4c20faa7cbbbb3973dd71c5af3a 0 0 0)
def q68 : List Nat := eval% seedRows 256 0 v68 []
def v69 := (bytes 1134 0x282a612df6cc08bf5d0683af94211af13e53006502cad56efeeb3da74728df731bdda7ff0d87393c9e246588941de873e15cfbe71dd7b1891fe77d62e00820fcac83c6310b321a73a08451ac6bc3b961661882836e8071471af2264aae06d6909b445995592a773dad5038258cceba4f4a01ecb85b17c73fc638a2aff8829f3f83988f1b38a997887f456a81dbee35813bc12a61090c57c60d44c34845017aa1ef48201d96d628fd499400925ec5ed4a113b6e61bd7f2c2bf61781bd84706476d369fce4306d4aa77114c448c2ee4055f68891f595ebe6379beaace8dbe82ec1bdf02fd340313d47f6449b2d2853cb5cc1ff54711107c51626ab94d2aa8bbfe40b50bbce1a281358f29844576f2bfe42ed181ff7638bb95b753f679cea8553d314f6a6556dfac1abee13cdd338dcef9c64842537daa26ebb3d7b8def8208996ab0a453b2a56aefcaa503190aba135b5efd6b9259fc76fb78f90e791fc15f8d04a96be4f71c09969c336663548468d6e9e5fea61573b5524340f9f70b57a9ae53479e5e308b4b6955a15e38aec4847a31360ad41c70ff23fc44e21e4a11c3163456a25eb45d4b6bcb7b0f274fdb94593c8a27f237a5d91ecd9c87af26784d8f871937eaa77253e44640b907e99eef85d62085fa64b3e001496421ed49cdf65da6e8795a92ae0f1213595e3c21ca6a7ccb879a8acfe5907df80f06003637b8a976eb59848d1cf2d6e21cde6b116fe3575b67fc5323b5bcfc9eaef07f67eaf98b875923b3d068b717d12fab6b9aab77449b6dd28e9ca27c5839a4e099eb18f4057eca0cced17947495ffffb21158760aa8c3577c287634786aeb45b1729f15a8cb02340369a2f862c0cb4f2d2874de2a3d5ad6a7fc010237bbc90f1fb9b40f5d6bceaaf85b58ad41416c1fae97e124952e82e76d4d4ced579bb580dc4b9198108d61ea064ed6ed002ccdc2377209d130577f8fe7061cf071dea304d63a794c9294ceba2670e067c3c90481d1df1059caa3aec8d6e4b109b925e0493895748aef3d5a9f488a059186259d60511a0682a94f62fc605cfa6c7cbd6ba2d4ffc20449849fdde6cdec2d9d665e445ce8940d22aad19b94fd8d5e1693aa6aedf4b7b9c79e75275a05632357d353360ef5a0c8e6de36994b374e5e80b2d91c16747136464dd1c3fd36a9f432adeefcb6307d430234a1ffce71583160ffd71efa5c79fd6b375db7b4f83998798a595726ebf479863289a6fdf0bd847164e068b5deb9ee4d16655cf7b89fe7215a7f08e32dc7563d6a8a450671cee8e4b95d05a12683aa497357501afb6fe4ab3383a58493913635b22198573dc866b9c20f6df5e392b31ec511d86d6a195c23e02bfc85f7b2d10af4d4e95a8195f172dff220b6391390d78810e837336c691c4c251aeb21bcf46dcca9891e028541238d12d18abf51c5cf997c36e9f165c3 0 0 0)
def q69 : List Nat := eval% seedRows 256 0 v69 []
def v70 := (bytes 1121 0x10f3c0a3a5b9d3af2ac3d14ebabe53f7a006d40e7c998945ec40bdab39c7996e6214c0ed96f7dc2962c89bfbe585e58112b953dbbd77a4b96cdb4ce3d3bd7a6db81bf10a1375784e97eb08a532dd1cd223f21ed5968a5a6b5f26cd016335dd08404cb7dc49e566c94d55396bfc315fde797d6c3099df300b4bb26b76320804260e4d3367f2e9f51b8f25b9dde42782129ddacdba07b8d2a06085a2ddb4c2e5e5b11808fbf4b3b645361dbd821d15ed73ce06e61710244de1f054154ca32f8a78a9abb42dc9e52f50ccfdcb8b9898de1c263405ac902aa931fce4cb73586a5ea7ff9952561684bd251526bbaca77c31adb66cd2626c754e3ae80b487f91865e805e442b2089cb748f6663aaccce6520f9c829342a0a7c5320a39320cd3ee508276781bb66ded7cb219d3607ae30cb80a55427c35d0aebce9c9a9aebcdfc183fab1d9ef45988eb08423f84608316d0a3c3773127a8f6d51d3bfa7ee9e67bb0c3aa66b2db09f9bfceff2199ce8ea8bc0bf7f125df53d681b177f81b8275e1cbbd8be4ebc8ef3f3a8447532c22a8791004f089257032fe74519e77f72ccdfb971afeb6402942ef689a1bdf2501c60507a037e22dfa246d84cffacc5da1c0e123487a4c77c4c9a50ae66271138602eaee1a34c37a0064af2743802ebffbc8d5b7eb235c6136eb0b8f61bfdbb2b5278b9f44414e5416a1a17e30817f24ae5391403a5ad3e0d8a4fb92aea872c7e4a1e5562309e128f46b6b5a7cc4126e34b489e87f18b81604c752d83d0e32ac1ac67225d173cac620925f350ac06c2654fac1e03840d399ee7b4cf057cfd7172604b583f4d69f99f65aca21a27109613ceff1367e94fd841095564444c4e685ade38c7276537cc24389c4cfd948a18c8fdf8624aad3ac6632c3ccbb4065fdca9785740ce7a3efb66a1e68b29f56e27f6c5f02e86b0eb0c58b39321e2702a76439d652776ad994051b3f472a89e721060f87b2f9047a883e70ad268482eaa4290a13107bb1ecf7b2df0075f29677fd33d9019097a9863c6ee9143cd707e95912ffc118fc56b76e642db7e6939cfdb1854e08bfa8d58afb08b9d733293db1e4070886cdc7f9ac6e8b15b07bdacd64cd86c3a8c166df4234890c0e1d95e100817c4708147a0f2f6e76056ecfb7d17034be6304019e3f7a19bc2dd0c6b263a26c3d06d4bbda6ad590327684f0c64031ce2ebdea80813b62a9d57b983878d56661c2f51055126df5aef4a55348b81d507c596db5df136a11daf8cbb325f58287809c69c2f9b269bfbbae65374e2516cdbcc56921716241aeda69cd1d082a53e9c53dae0296ec62897f3ee7ae60bc3cf7e3e8d81b5418782d7852d7d27ba71c40ea1853709220b4efa93be4ba4a97cd9d2c8601014d9977ecb821efa69605d89cbfb4394d23ddc1ccdd8f34b8bd509e960a6848d9bf8e 0 0 0)
def q70 : List Nat := eval% seedRows 256 0 v70 []
def v71 := (bytes 1109 0x27182222d69b7c99037988e1b6ece2005f6903ebacc5732bd8d8b390414488e4e6ce9c29c07f9d46e48cfd073138091678511b9469bd5cd17a281a222fabbf3ab0aba372eee52a301064dcf04ab0994abceba4f84f24837ff61d6d8d537da691e05a57e4bd072e1449364797712606f1089426bc0c860a10faa2c00f5b1fb86145967ebfaa7a3738a0fb1a23e97e55e126f10a55af688485a6761823b13c7dceb2f8bc342c0382a16168eb5f0dd959d46610fb6d6c7fdc4d080f1f29aa02e0535c49f4429ab95e5f9674d9bebdc6fb153a4742dfb93de9e2a86c324fd2edbc8f0f1a9f249b8923cb4f50c9d5e9c9a67cd27e30c60a42fc3b4cfe24d2848e50325205d80949b8f4bf7c05e8c65f5afc75f0019d4cbe3d5b06940a725d5299ac1b05389640132cdae262ccb022a5512ba0b4acc2daaccefe481e8f9f15f6d96dcbc754a619d7cf0fb337a0bcd767584004b0a09fefd7593afb72a00f62cd04560be21f963bb95a20abb98fe2972968592dffca468c3429b11abb9caf1599d6bf1851e4663c8075de5b3bf94ce3822ab68a5595725e7e2f35a7bbf32ec042105697945128d5901be98850705501f0c5d1b1246a81c044769ec9571b323f3dfa58073776bbb280f4db925c0201bbdf4ba3e31732ed2d57cf83f6343c83db74a8f3b3be9c85ab928b8dc3d4d2c08083ec795b63b5638b3332a033167bcb68e7bf02065c9fa362e7f6bf1cbfddb592ddc2b06edf3688dad8165535c2a39aef449aa7d374f3a1a847fc25eda20b7d9add8d8dd7eb78024590f9be443dfa201625acb21d265efbb168ef0df917e33ca4cfa71f1c5b325fd99836b7051c8027dbad9f729c0bfbba18ce16f0b95bfd830b28d9b647a655826cf1ccb1a5e6bac249f98afddee244e2ba881931dcdd4761a6b2f4313ad176740b93dce4ea986dc1052b77f6e190b7951dac4e8f178b63b16bdd37be09535a057420f2335d63284a4b56dd4a6ea8b215507dfd13e078f374f072f776296fb4444642e58fc1686a4db4832238b17da8856f2ed8b9cfe03ec40dbe62c9de4427a0540cb4a02663ebedfb1108d0f687f2d9aaa954f6f1b13c5f4e0dc1a2e2be36261874b557c4785e9a447ec7dc6f5baba2b862d365d8867be0c81194d1d3a025ce047894dbb6188eb175fd0999ae5d4cfeb3f4da1a74045adcdc3ef3f595bf91fc19c8017bf8c8a966371e5623dbb485c3caf6c20379534d7a4499c123bcf230311420c03fe3fc60b3c2699b929c6ef91ece593d59936ea04dba409b8ed6a09a6908a4afcc33b2b86536193b4dceeef0fdf2df1d14b1691e75b7c15fd178215b425b1ffd2264c35dd2a8f94bfe8b6e20e30c7f5bbe0d5b7493de50f04a2a90a7ec25c9a0b74f080de8ba7a2c6848269250716934c8577c1f77bfa79ef6afbf08faceddf971863636 0 0 0)
def q71 : List Nat := eval% seedRows 256 0 v71 []
def v72 := (bytes 1124 0x7d1c1e171fb49ec64aa7f6eec711f11419b8eeeac90cf3d37d407c6d322e9049ae8feeae30ccf9b6a4f3ff0196510d920d012c21764a1078537e562811d0ef628b59bcaf1e8f7d930b68aac8674dc16207e84219cc2a99bd87def6fd5ed138d92744862271d000b2c863d8df428c172f65b075a1b0aab248cc293108ff45f28c7c7391a5230e5ec6fa2f9f1bbbfc2a979839f3787773e2125d1990bddf6cc534ccbaa6b26bb44617dfdd30f71df1d40b0d3743f5c93e48562b5951f7cb0d4efca23015060cb342320d3bf24b8af118bf9ddca096e3c9458ae696180bee9b2d999b07402029b6444a6aa90c080590e3d7cb5490175e11fbd692e40264a65c9a26314848dde7c745b75da7abf18608e4459b3c505948d2080666e8ecb0c2be65e5fc3a67012fd37616cab3d4ecc7ce3f48dcc5d9ccda1b305753d4680edd7a6895c1bf0f99cdd406baed4b145031fe617304d0d718be5f2b64eeec47903e6eac16c1eab46c4bfdbe5f774b35af769bd385d3d0ef3670bfc66b75b6279ea88b280db6bb3f8c80b588f8a142348b6f7d3f446af0c7beed40db3a60334d79f709bd830ec3d48d6d23005275ced2d4aedeaa8ac770dfe5760d5f27dbe4ed4462af3225667b29767ccd0e9dcc869590984df7186a32ad0df772a06039f370aca684736fffecac118850513c4ba53e57c74df3bd99f809fa1d095156bc4b0ee14892eda8bf9a27d4365a955020df75015b64ac8847b381849288d197a954b78a298ec49f3a6f807441032a2f22e091be5ad481d2a69bf0bf8cf56c8509bbafe39b48c4ace57c194e771dc8ea07dfed43e3a8fdc00dbd19be5b2158e1c50a43fc2e81119f50135d4c79e152497218b0087eec1565a7f984868fbde191bcc1727f0db7f47cd1d440083f3e18d40fde32846a848ad7679bcf3d2401a107a6ca42ffbaf284328f899860310cd757f9b161f6658829034ded855e14915de87268cd69312b55cb953c5d63a1e19e3d27bf2e5dd8996cb8b97b8f0d9a2118297d2a48cb7713e3fbb6ad82ba11e21419d59ba108c500ac51d4ba896a8635935068c0c436d2278dfe98462c7c7342a00c656f750700143e69ff56fd5c2c6fb2f17ea9e2311cf19806e6ede47392b1ce752beba2d0b8b3eadf04085858b9aef87de28249e4585fb439a7453a5bb48bcde1ffa4e0abce2fd3205372d79afe031cca5cddfc0d625acf71ea0f58652fee994f5a74608b1e97412473ba422ff663801a827ca40f0db9d49ae100b684a8903fb48f0115e378fc5fe19c43c310f5630d3ae4391e78440766a1e5862a0127bc679c6f0f79652ab10680855d9b7ebe359fb9732de446e1d7b2bed8db65d8352c7867c4fa3e229117cf3689553c75c9735c2fd818411ca6b669baef5f86ecf5f259a5f3daa877406e462089412d73acd90f2de730431dd8768e02f8e14e007c79e825 0 0 0)
def q72 : List Nat := eval% seedRows 256 0 v72 []
def v73 := (bytes 1107 0x6381cbb76833e49138b48c75506ccca230787581522589ec8ca7943833d5eed389354ecb4ebe65e16a6946f851c41c1ed443326e15cdbd719fd1dc196a226331edae322e7866522d291d37a306e3bd76504c36f49605d97de881d6dad1136db6036bc6a1eaef210ef75f4d5d516b20b6d737c6cb3cdfd58f274592d6f5440ca1004bdd0b2c246090fda61d3c325889cc3c406c29f46f9f6fdcde6bb3d7aca100a063ae87e3e18fcc8715862dba92b3f4ec6ec21c0f24593e2706fdb3e1c54602ae558754ca17434300182868e8cd789880bcd8c53d669509dfe86e8cd062c4e9fc18d29cadbba978cc8673873097b22f65818e2cca988487db87ae06045d8b2c56cc8936a4fb047394c975943cf5e1eadbf3808658bf2cc641a3befd818858546706a3a5da15b3af1fd4e31e5ad5bad7fa74cd05a48b7711148ce47d6f705ca146160b90aaaa5abddac8c1aec17cc3cc8669772a6ea8b62fd367a6e76e16d76e55528cf78adbafeeaeb996b87830bcfa015dd7dfdc6694c1429f2d5d2ad1dd70f697d698d0b43889cd0f5d94cc20fc90a57fd85ec7c3b217af871178d3504e4d1615b690c04c349b10d6d10741546b1a948066b53430d0974300e7772dcc870ab2d2dedf9c37ffab9bb566362bb2538df0ef1b13c450702eb3e17eff17da3bda986e1af6b864e91759a36ec7c7e1d07805605fd680f4741f7d9736e9ade1e2c9240db24059e7fe5fcf526b15b09048694ce7f419532fc96cf7a0f66aef59f6cf188f85e3716dffec621928ee12e86bebe117a1966abc67976816431388b1811daa213fb1e5961765c56edd1ca36ef3e8b25b4f1a9e980bd6efdbb9c790dff2ca72c8fec6f95015400d4faadf9dbe390079904a96934cd7ee54153bce952b20724410c47dd3cb884ca1947831dcae65bd5974a6e06526bd1e4d592f89ece03f15eb1813cf4538ca54baab1c0a4d00f137285c1b15655de76c6915bb3e3bb40438c37807874d2fdc352c4c02759e025b2f69d6858cf74a46af9d37909d2824c6386f5da024cf63b2ce1b60d51dac2f482b54d3edfa4cae9eb2980297456f20a6480274664c637a93b33b8fd09efc1688abc25a2ad78db5944382954724ba5a9692a505b3d5788d54839993ff290c87baf0870f905bf87f909635e62ec08711997369ab0de7f95ff0bf25b2d7deda1a4e3c41aa702c61bb7f666ce11ba03a019e54f3985b0d03ed2352de220c2c1cd8877140f37ba54db9d1f4682c1de26da6dc1e0ec42eba8a3966e59238cd6d343651fd4886774e343f1a4140a317ed9c558185f8521e468af5342dfa5e6198bd5cc2cc968b55ca205b35f2b1e955b42b08da5d737085376dd0e6c4ea1aaac964bc467cb480602f7f5e069de817dd9c9b7b2a071387a791f8c67ab46b63 0 0 0)
def q73 : List Nat := eval% seedRows 256 0 v73 []
def v74 := (bytes 1160 0x1a7a27c6ab9a3a1faf46e74f9dc33e804c1f47c9a7fe8676d35e3851924540bff45d60fc764ac60ea1df81f8915c56d9643134b6b5739e4e80c46cbe49ee1323e1ef08aea63b2a76af7c339b1a7dd45d2e153a677563437b27a98d3c9f91d9a43c16c9a5482ca7679b9531264e17c64c5f1144918accca88f2862ae41ea159288af0dcd9ebcdafdbd0e2fd9e37742361dc6d746d05a9371051c2a70f8af3d79d50cd054c7e9a50bb11eaf76f49d0c8cc2d440202babe1dfb0c4b2b3be49f5eb9e624cf007a7ebbf9a5c488fb7710518d473fcdd9863f077cb0411b34ea12ccbcf373c09d15c940dff25f0e82483f560ba4b3834876683d563b6fbe57853c3f6a70685c9bedee3de25b30420f12adeaf472d22ec561b5a05f53c49f7f738c1024a9d2678abe4f3e2b8687756035cc8001bca528f5b4a15c4b1ecaf6c760ab18ba27fbd8c89f8a2a8718abe21b0a6365082c26b35b84d82c7b276ceee24caf5898743785c6d689329997b387f660b47d093c4a5cf861fb4327e587c530ffca8f4592798eadc149780cfd0304be20f9a0feb2bad33ef564580f9bb61463806e7af059ede5e25c012151e9a62951a153471f6c5205554084219e18f1853c836fab65be0863eb9b2f66595e74817a5e55b112f55d9335102ab81347496f0888e6f8de83b95b389eab20d8ebcc17c7d93536168422db9a494e6ddfab1e085290fce147de63f3e88bc043df425236f641383a43e6879a21566a0177995763f8abca42ee0dedfa3e4f87c934f3c3585a8c84d624e6264a964c0efe18a1728722af71e45dbc6603082b5e457ea922bfe201d6b6cbfe6c72f57b44d45d9a8e2b482b6537434b933232d94a755fa98ac16f8a4a9abd47047ef29c5b30b2f73d06ab95ae90a2bf24c9c36ed7601597e726b87de911e9137f205672029315f0f3927d0be47de4bcfda89a39d5cd022a50db549b704b885663eaa60f92cd25d1ade158f8c13fc4ef72d0012c97f799d040fbd05f3e869961011854a972475df0041bdb92a71dd469a0329341e70450df8aeebce869514d1f961b7ce56c56b50c6dfacb3274a87e5e42aac37bd1f58a41c8b2594ee3e762f95deb16ef998757491e48e03a6d5e211c34ffdf3385527f0eb11504e64959fc3a3ddb6decd8548ca82543bfa83514dc1782e024e2ec2a52c3878fcd8f13f88d9487681278e511efd0269a97f265c7e6b36e3a1e5a7028445664d1e0ba08dd235d8b8fa35534b510df5543d37bd0ca7a1e26de7d63b78e3f39b74604a88bb933f83ef6ab0931aab7367cdca3cfa3fe1908271f7a1bc2914366829037cef81ffe1fe6312a8273841f58c5e72ab7bba2fc6c203d07ce33da61af3d0c37840c375bdc3c81b4c38f16ce3cfa35c55afb11b9447837b8186b30b43f11593c5f0dc243e13ad61d3467df119f672d18b4a305e5a7faa91468f25379e6d3fdd04b91b3e2a7adcd326a0ef50e622e95a2dcd10b64620501744ecd52247687cc2d9ab 0 0 0)
def q74 : List Nat := eval% seedRows 256 0 v74 []
def v75 := (bytes 1106 0x129456bd5acdd3111fd97d5b066764389e923b56a2129dbf3e4b4763f47ba876d96ae73077607ab67c10eecb650c707958159fa76f5556a2129b3ff2654371083f2d51f58e0fe1442b25d9400e91e76708ae2342e0870999de63122e2642315e64ccb46a93a9f0ba921c43359e29a390531bd37cfb39de786f7279516c207630fc909942612d7b3809ed4dc8637d884a77b75b35744d4b78bb48d24954358d6f0b3c73f2480edf7739e404b10f4367feba1ab7ff5b896db8443596d02eb0561a6d918e82a8f1e43a72537bef7e0c2182eca5df59b7e8ab962efe6e817b24e1baf095dcf6c6e9ea28f3d498c2148a696b2f81b77e8a0b989a820def5c3a6493cd3871a6878f8d3ff764ef29421fa427eaf8eace66fe0c6b0975be47a2605f5980cf0bb459a2b3d31e4b6b7fa636cfc6a5ff219c689490a8976c52521729c395ae1ccdfb5f762d9b6fb0afd68ea9fe08dd04ad6ca9e02a5779033351d887e734cabccb46e4a2113b50ee8cfd4a0d58fa911e85acd3bd2ea44d2131fa65a24f805bdb6aa346a344f74f48d08de50677cc5cc5c80e078d8affd7fc9e04be723262eb82a430ca0a4dfa2ea9497f989fa271d57294d8cf90993e0cfcdf334fa0a1e608187456f7251174104a12f12a2aff59b349a45a3c445f43b6976aaf5264cc039f1ab9f9bcb5da06d4f19e5fcb01700662bb06fc13e12fab1a0f877ff6c45ad48cfd32e2b5f8e16ed177bf66830812083441105928ca5ca482a0a34b26423751f41dd90b7c4b90af5de4c75826f262cd9d4cb3737ba2df80b86781caa29e6f2a11a5e0949435f407228e2322ed2e963b80fea5493a97ea40e8063b7233ab2c676da28764128501c1bc2e7e452c96ba0535f1d9660a854adc9bd3b7e98cb15bb5fdab57102e47605013101a1f8447e24391738fe7c8e4af23082371941ed22decc7c12f18534c18e92ff185855140d994137c69b1a7ec6ee99540e6e26be8f47dd6615ef5c71b57a749f65d8ed839f8b4e4d4fd79a1aadf23f77ef7971d13716928e9c2070b89758f25fe0a64c8e7a9576916a8deb57688851e4c0a1e41503d4e0091f3df31613ba3e858c5b561d2b90b78d6cce00712a6168c3a7e4dc49a5eb0ec68256c781d518cbf17acecf09040f5b7f407b0d67578bb021b9712b59c3bd78c789dd2f5859ff6d5ee7df0234485cd4aa39c9f293dcbd62075429febd66460c01d2f8783b48cec8866e33da0bfc9afc8a99083353b282c8c992c4ca4ee4ae8e3866107d2db440e1e488a9f3090a8dfa8ce971d5a1b040af2e69c24ec514e4dfd383b28547adfa08dbd4b4a8602635d449e7d2830c215d8e3e4e069b4dcd3333f9d2b334a642a073e1bf7bf0d823649c01f8d0edda9356cb8d35a2f524047b47546920a37f6637990f5d5e772f6c984249a3742ad1cd2781d 0 0 0)
def q75 : List Nat := eval% seedRows 256 0 v75 []
def v76 := (bytes 1147 0x8b43ff7f9062363adb616cdc6174e8d4bab11a78fb6c7d1f157fcdc79cc0b05558c010fc7cac2ef9e600cc2f9135f4921622f1a9f9182eed4aaf430938d6d68fa0b70107f4762b93aad84c0c8bf9247490d08d530daf73254b4090a7adf7e5be9a48ba13e9827e1d77898b82563a68dcb2cc791ca888a2f4fda299f8c89f7d13121521bef13c0be002066ec55af24519a41e861c525bbbcaad5cd1b17d1ef1f4fefdc67bff8f78aba039fc45c1777028e57284e228bc22656b991605c7826d503d603dc2962c9a89cfbb9a9784681039c1addcba3df70e3427c41a51f5b2370c309890425484bbf2b8eacc0cf26deefbe48411a0385650a528313a29b8f6609fd31c2acbbd31f4545bc3e971256b1a40b288a715a59f313a285ca0ddd64d6f5bb14a0fda184181f48e1c91d1da560524ef40d4fed88320630b455d1df6e941743ad21126ac14b66e17bfc5672029fbbb953749e39372b5c38d7b2a3ab18f33404614d9641e79fad52871730b79ad54cee5e1a2e87d04dbe36e25dda8721936f24bc63dc725089f9bfc43d48670773339e50456b7624740ea23530da438c952846ca3fbfbe39f3838c1239e53410677c2a0f6eca465f53d3cdb4f8bfcdc9e04db1f74228e2866ad09b5822016436bf5b381b1c6d158c3878690a32fdf17169269c784803b9acafe7235893fb956e4f469ca0a4841a2689446748326ddd2fb2023f2aaf11c59ed19fb41eb2567800ed247f1c004a1081cf7473f10503c67d60088665a5bcba05a939118eb84cb3a187178a6c1538b9d0fcdc66fa7382d928ed70774637bed5c54d2f0f0b21607e49fd400e2d4ad4bc5a8427fcea95cade000ba0781e384bd19fadb07ead8184f3c687df400fa6ec1adf3c412b9acf1268208d4eebf85ba3094b4c809c7da7b7b8490ebe4fb5d0b785afd6c6b263d8c09a45e2a99e029f7d3bc4c4a6f4d27af53ae8987fb9fd15f1df61a7e7c04b9fac22835562357b4730c94004ff2cadd7a9553ded338c1545f5e8f580557f3f82f8fd4d358c9062104b906abf774da2aebe3b2140981d7e3e6ce26832ed41d5ef947fb7931c95e8db1f6348ca535c873c75ca4978974d7a9f0e78e4ca207b5310f86982b9a14d3790e3179a03fd28fc37dc57a5fd43651264042f275a387bf1940425fde8ed112755f39b2eefc36a0f45cb52f55a9534502123db0154b6129bab919bcd430618884b404535366fbb3ff5a0dad1355a717035ef17f53eb37e19b7b386260d2919df839c1a50e0316a9ef1c74ec60eb17498783182efb43bf89f2deff708f8614c430ebed11817bcd4bb7c95c883d45d68891b7c1bafc31bee95003fa582424ce69aa1b0a48419a5e033722588bb1d6616503d72dd03b94f0663c7c350ef5cf4133f20c5bf00c5bbcab1886ce0310130f4f858a2965cf72069be614409517adb744ee04d25c58a5990af5e0216e42bad6ad06999f4e4b89b0b3f375173b8fdb8f 0 0 0)
def q76 : List Nat := eval% seedRows 256 0 v76 []
def v77 := (bytes 1105 0x263f624c2a06e2e91e5580841d8479496ec9ab528277ebee7038eeb06f48345277bd89e62b5d861764972aee1cf1c21162b968e10b20fa5824fed553c530c27bd338e90a129ad004a1b17aaac11977311acad7eb08c0ce943c881c8e489db988b4970f8f154a218ec9f22ad9c712473bb92f7bb51f869827657c7e7832e2b37f663aedccdfe4434ddff1a277490d6274f5e8514ef29d7aad085a21b036b7d549ea5a5e759fabb657abf0f5ff5dba578da12c3408e2f9b8ef3aecc8331dcf394671ac6d8affcaae16d491079d0bed7cea3e4bd3ebdcab1caabb110509463878155e99c3d60261fcb2d1eda8e6e1c61cb75ab7892503a8f0b3e2b4687f8a8dea4954cb48d64db90a1766ea9de095816dbf2438bdcc5d7969ce55d59dacb13981da6d7e3ccf471488af37f1ca5471a5414303b845a92c36a33363a23e25e4bbea01b3ce4b11382d68335582b742b932999f2b77873bbb62158bc8b98cfa5797165eee41a11b9c46c43b05515a0e856d0bde5fd2cdc08b74944d6b738c3ae84f62cbdb67760d90f30572ed8ee4edbfc3f39b9eca483397e3a2c348cc24fb49e1fb9f75ac888a6048f398453b2bacf49d710af8600a5bd965107cadea68fd93a69294d773b7b0de24a0872d54cbbfa482c9826d54e5e93eaa0a1b1beb83dffecd4f3ebe843a99e87c8e862115a13415a120ba92561e1df2aedd07880a28e789a7c5d95b5d48a04007b606cf5284b208e3b5a06cfd17806a707c4c88b62fe8c10dcae6d0c9267294e364af222344150b3de5f56f956059fff1105bd83095fadc512535b458023a5d050e9caa577cb1cbb2db54e6bc0cf62e9a0432aeee5030c665a8d792b80155b042f9be69fb0850b70773dfdf2b4a2d6498fb3a2ba69bb55af217bdb881c82f8905c02a792b1a8f52227c5c2e9f52fcf582bf71d2ac5966b6f8e092cbb1531535716fde24ad3ba794e8ecabd7dee99886125e7c4a2f4a42a7ce5210b0a06ca9b565b3e0d0fc6d7d1c24a602f4422d0ed266d156e906b1b77277985fe536c65537f450d7733bca438b01608139a5006bdd498f60ee647986da2f9acd552d9698a9a2b1dd7ea2b39d86429b3bbdb1238b32f276330d5c0316dcb4037e26c98cf8f5ef133c9888b1142a417a9c4056bfff072398dcb57da378fbc1bbab6db5bf9185254c8c589fd127f9d595081fb5a74de794df8767703031889ce65a592b9b2bfe9421511da36be6df85426a23380fc7b700aa946dab46e52ad296b1532a85dcf333e268b4503565708b688bd7fe1d522f9964f79698c5f1271a67346f5f0daabfb9a8a544f77a989260d0d6ccd69e7e2ae08a5844a955dd599fff99df78d38e83281490155b5a069017aa049fd52a662284e978696def7bcddff986ad3204dbfda9d5a6f354b9775ba5805d244de 0 0 0)
def q77 : List Nat := eval% seedRows 256 0 v77 []
def v78 := (bytes 1140 0xe4d872b23ba004de2fac30af67f1031bd7984fe134f488cc52204250db17261ef9ae6f768ae5c55e680ba60c289530e6b7d5783818cea57c84ed3638076a9a9150b5a41aeacc6f3689c16039e3172e30c158cc9ca042ec74cb6ce13bf32e2f233ef80d92f5621f8064b4bdd0812ddc2f44c46bb4b2441a856b4bc8b86fdd4929802ae4b180ad28f697f044d980f150bda13d53dc9bd1efef91c344a185c53e86e3c976909f5ee93f3e792a924cafb8ebc022da4cda0dd148875c8c779710b065881e50490df0be476078f610ded7aa35a22c661f6d2c664a76e3c73b61588cf47928fffb2477b1dc11b97249b3776dd9b9dee4ffc524103ea78fdd43e20e2cc0516e2a25e35e99c00706dc01f00ee9f42fdf3d572538be5e23c8c86d0c4b69fa552d964eb55176bb6d9e385b14ba6cf5efa33e1ecb12c3e070c8c9c345111f74ea3b2b54b0bcc1174dabd6e4c8293892ac9b430f89e1a4d93f87f5b23feea6d800d99a3b8a022d5c3049ae13d0b6a35905a8424b50cf2819f409f180f9ce146f1e16e83d33d6dc41c946e38eb4e6ab6c884d66a10296ecee3b8964756853efe9eafd3d729b25e76f8bba587739409ab5fbf0068d5f5e44b629e01f1a945cc8e300747bf8141efc78fa73db68e55e702d54cf28613eecc7d306ce064676254d1142640b44f430cbda0a2a66f32b8c51225ac226c1606a7a3d0993e9a94b5163c004f376febe4a32ff6a69bfa0bed6d0b14e5ebb1d8e7f1de9f10ffbc9abfe308aba98c2b72831061b4414b33517637599642ae38986a720f9afc5e34d420cc159dfea8c6462e612b1408ddd7782e0dd6a38201043f324a183ca2eafddb2daff1e0e7d2baea6ee833320dd0917310ea082c77f06603256036cf7ef445fe91e9020b02fd435c178146730c484385409c686ac0b08b932cbc722b335471fda687e3af4e31697182916b9338ab7caf19f70a976cd5e6a8b6208892b5e9a119e2fb86590879ad3226777e14ad0740e712cfe30964ab78390caff49fb6caeccfaecccb0396d36956feccd078b92d59460e91d6679584f7e28aaa39d69f08f21acb72ff269b11d51a387cf6e36dfb0ad5cbac72bb341e513bb31151336597253287940656fe18be9118418485a5a50114f5ed211535e72428158f8a662bac981ecf2f74c3f4f11d0d0149531b5758f3e053f0d3789ed247e8da15f136183f3595ba45f1ae0a0821926eb94942ddc617ef19fad11634d558d816e1f9da164da472cd7cb1a40b38114058e36c4d1696c4499ef2d2a0dd7cf34377b94c6ae91b62ba6cd1a51f25739c5f2181790dbbc1e1cd9509e64bd493b77e2c5893e081c9709b62c0d062f05ce5a67e0522d2a0aed4073a2120e5c328af34752e64e1ca55ffb402d8f72ea27e4bcc7c5d84389ab3e8a37d0fe3312aafcdf57e18885ad7813ac080a2a05d33f7ab49d88e8b5c10877cb893a551e826b1bf8ab1a215177da62f00ff02e0a5c5 0 0 0)
def q78 : List Nat := eval% seedRows 256 0 v78 []
def v79 := (bytes 1165 0x281ba904321994b2e4b507cb3ec31c651ac5b66a9059ba2203e14cce72d962019fce0c37de9f9640f550ddb216ab566f06283d80d75a70ea9c7862f07db0d81346f0ea5d20b491b10aaead1d70ca14e820aab9fc9e5d2bceb68edc262cf777c5edb2d6ba930bd9a1b47ac27e77deb94d16a56c0b0605f5f9e303a5d275367e629c6d4661c0cf2b04c74f17422566408709a68adc711db0646b57f9ab7426144570d7b2dd21791770d4aeb44dbac210bea7c459157e29583e18e73cc584d5a8fbc9e7db07f283492212f5f4f68e2202d8de8a6c6eb70246959b298d9367726fcd2109b84aea9d22830b31f0b392827ef23cd2825bd2867238a82ad92f3bd4ce8b98b36d7b537df008059443f20e99c41832c63ffaec1587f228426b9b66e918e9600f96e7b81ee411e30765b9a00e379578d2a2403b7dc710946f011195c4a4aea180d6389c3d64e9592af63c94e53a2aa3c60d1caeac8216e6926ebd5d98fd87c55f613b8279b5c73e389e540c1d0f6881bcf67c60aadb67cb1b0b579ca1827fcb64468201ec542e6bfa6b430d9cb1373343290995c6327341ffaef57176d759222f9452c44e32749a772657b508cdb158a1b7ca3e391c4feb1eda72595712ecbf9e55ba2a008ee71bbd3136ba12caa7f76359bcc55756d00fb331d394cc68b72a1683c66a9dd53294120fb1afd3185d863e9070440815aa4371ff59fb00e7a6295e508136c953c2313a0ce84a0456d99fe793b6db848301cfdfa1261c05917ed6d51de5575654f917b4488184cfbda5b3d380e796934eced3fe7ae547b26934035c294d4951dde70596bec11d869bbfbbbb8353b07b14a1b87256f5d22d390ffd8d24f1a35010468e931dd9adad7573c877a1b02e4ff2da543d8b0d6ac8f3b98295c035f7c185ce390ae70e3b3f9f7be0f90992fdbf40596d0457123d3e3f2f3884783cc323ff6df59a775cf8294e42358d1d417a315d13fe3bcbae25aa63d93cb8405217b00562687d531e3284f13e6dd26068b08184191525e9f547d8b340b193d4a9badb7023f6f816eceb84f8004ea8058dd932791acd0c9b2d65f9c7f7c5d00139c80dd5080e03b3c6325a1a9dfef9c1d055cc82df7e5b48a0256ff0d9dd0216471c8345936e29dfa1d854de817cd3bb732a6038cd5b3b419d77436d0b2b41cc33c3e37b010e73a24000983d102b4676e1c7069e3250b6588830b6831e03d3770e5d84fe6266ab9311e970b86087d5cd5aa353cea0831304d39c597e9fd96c23cd4a4d9c2d6927200b628ebd106baa493530b04fdea224a3eaeaf84910f3b899b2d8f805142a3a99954d8c606f419a4bca2b21331d7e8c343f9aefb72dd8cbba7c59b7b5d5133e6041b16518a5d3371fafffaed2229df60cf1633e75c941a6e20a0653619096eb925b439990897ba3e96437cb9f5f31ec0d7315e6abb0662417b22bbc53c71695b5f9ed4a3777c5a03bb0ed8e35730b61f0e6a685f1cb399fdc82df85b7e8d17b8 0 0 0)
def q79 : List Nat := eval% seedRows 256 0 v79 []
def v80 := (bytes 1132 0x6e68aba4b9733515abbc71579673fa6cace5506b3c50254ad01e3973fd67bf29f17454228228ffec036ce58a56086b5376064fea99468483d09519d53f4d933a0eab7da77ebf5c60210cf57707970a86b466d36c72b71396373bce7ba04c09e7da626adcabb4b1b42bd6e7d17d5c24aa0b561fa1767ab7731ca06fe6a4ae727728e7e81403c523fbcdb0ede23470b495b75641f6c979b5dcc914474703b981cb8d8b435ebb71d770fb741a6ef486265a4b0caa33e026c38ceba9c5d163c164a1548b1d6c2f1a4794e17dc13dc83810edf569ee6b758c56b0e54365a98207154137dd12e884210f288de691ae640ee1ee0a584932ee31d68961ed27a731fca079be81a4188d93aa3e966141d670e76e53bd5e1448abc7cd6cedb2c29c581007f383f722e5ad3de5f9b9ba07e7589bfdb39f092eff8207d6d92664b10a9a7767cf104b0ba701340eeaefa8e9292343e1d0742d4f3ede35ac3615cd63949d40add4654466b7c7de59a601fe480be6343436df4d7d41e96d43df4c4c5e100e7e347350bd33cd92b46cc71a2447d5a9d6986a015a3a9dfdbc05faae47a57f5fa6e41c7aa0283a3fee7a609d06d05b660e8ec5b39e8d68dbca2efc82a861c33942c9658f45fa0e360ecc5a615f455ac524a4fd430f3dfd925c9762170921c637082d54feb9593b91d8917d96e7a4f2c649af0b8479630718ddb644197bc59ebe7d9bb74859a53c798b06505572a516426fd8e24f972326269d44f8ed5aa24bf6f4ee52353b7f7e9fd18df21a481fc6870b4a9412eb4aef09c4728310a59f660c45b817e53c7fa5443b2a9c4f77372970b3c1b02ba024d5f500f2d43facf25876daf4b512dec848725a7395b1d4cb57672bd7e3c989a6e086624ac74806b8218f5c0a74792f3c134c7021f8b771286de88956e89fba3d6dd14953b715d24793b9a9876bc8c4f8957ada6b174dffe02be72e1efe57394b8b2eb100957b05cdb4c82f07efacb667fe283ae88ede4491ee826f8703b5651ac46505542bdd1663442b9bbc37111076e1438deae67b1db2e84550af3c32815037c701f17901d8fb3c29dab4a88e698fadeba10c522acd7495fa7d22b2805b2dcd5e523cb1ece2df5c62a67d2a71e116bd9eeacce885cfc74a0fe55fb81b278f349e7fddfffd8c29e87dd911c9de0c9946db22115220b524ec37efecee6fcdace05361484c4992b05d344a3ff1dd5889826a13aa192dbcdc8917ba7b0b63afba22ac845de6c16f6a3c3d39c7c3deaddaf5b22805a32108dac59d817e9a3e4428dcfcb0be8cec805c7654b5246c3af5d823cf12b1ab2bcdd31bf8cddf7baff6725915d251a2edca838e8c503f3e830d5445b142fd9e72bd9b70101cf2b88695cd4685a224a720f1321308c0a780d7be6af0fec56c2297fa9c4927e08d0d72f12c51c2ea7b776c0f79c6e7c261bc643429124b0bbde22e56d3bff9 0 0 0)
def q80 : List Nat := eval% seedRows 256 0 v80 []
def v81 := (bytes 1142 0xc4fb9d4c25218e5dc17af4fd4b5ce8a56d4f2953366c051c6cb6e7ee9ae5aec3e451c991e6277e952f824c859d1d6776693ceeae0894f3790b46cb81735019acd5f8bcdffeb8454204ecd7bba25f04428dd59c49c7cea0057af71c7b756955178fe15d9cae39f8c5d33087930ab8570888e9cbf15fbd0336c71f39118fb84354314af11cf84013bf040f18c55073a2c541da8df6698a811eef7661d57cadc8c73b2bcbd891fc12d72d22351bfee76d555ce2598eca5db172d406dc4c89a33be5659eb0404661486596ec789520ef79c0cf190ec13a1ac039787cbb77121a055d45cce3457cf7490ef8e941e61e2fea0c5119b5c8db44efc9eb34aaa8cce3536c2f04572b2b6d69c0f127e3f442fe298a00c592cf8a3d107a2734948eb7717a817891a5471f82adef0d2f9343c7369f49c0e909f670a4806ad9b57cb649aeb37c8dfd0166d9c030b3a2a128ebc575c3589ee2b371ab07aa5ebac706c34b3326403f9725203be55a46332c5a6dbf431656809fa6489adc808af7d8d3442d52dc0574869735428c77a8e657aa4e7f84055ba0541b32f01ce5868b440b6d18150a24a4aa901d232545b7af59837f28b1f860a84032786d90f952f4c85e29e5d3fe83ecb0bbe843923d6db5c7458286c3951d0c4728a398d15dc1142e3aba47de45b94a7fee5804972052355d4d16d9da072bbda28a9270e0025092ed736792cc1cf93d57a38bf28459ebfc4b0556546de01f6ab979b8287d15cb84b04e8c625ed63b26fdb95aa3d25b75f85ac832ca23d2af895fcbb75240200671482df7e5ef635df8f5e447837c834d69e9d5fccccf35ae68924e65ad6f8e3443332aee9205dc08ce007c934d9df1bc29f0698b6c461bbe97a496ffee8672f171185fb37e5ea20924c1d32aba9084c0a105d29233741a5973ac6942af0dcfd5c9bf79a11abc2c61fc118445f688f147d7e784da09225f83cdc011c7adfb3f39b0fe610a1e7fbabf1f2a3324c24f973cdedc3af64ae416766a2e73c668a6e65934505a052ea7d91d0fbe3985efda858c3f89f8dfe1b6108820f1b700c6bd1b5137b2a4ab8d66c6dc53e2f0c14cab6b604c1b7d627e6a8d32713a6c83376a2ad6b6552a839c4b0a2f838b5e876b942568d6ffb872b3023f9b7782e0dff5f0332a8fd0056a3438dbaa6be2d435b38609ddeeebe06977379001e30df46eedb0c265d36a14de30e6e371534f8c2243e22aa3d54b417ce2e57b6bc0d4475780fa28507f2cd6a58aaa5281b05147553623b606efbcb374bbe2076c992aa5fc23d5e2781903fe2edf9661f26afdafaec921feba7d30011d92c40ce437fbd68be00a71a8dfe012c92ff89439594c51ba6491b1cf10ebc3e78d7a2ee611b5aff518c7a4849e68a6ec8963439fe32cadf074e6ae917e379af260ada94ce0da070daa1d05ea6eb4bd3dfbe9cad3a93880ac4210f94b67e111d241f32e41cef1332505fa0783c3c5ab74718136f86d 0 0 0)
def q81 : List Nat := eval% seedRows 256 0 v81 []
def v82 := (bytes 1149 0xe714821168b825f27b325c4449310ee865c5c713c02f06d502dbec85160e92c1182244c54a283d19d22197aa7926fe794177284f0cac30b4c2b16eee2a764b5ad08f7ccccdb5ec8a5758b5078393e6806471efbc8eb883be0dd98043157a12251806ef9752ba378f7b6cf4920d0ea2a5031a9156a2048bb11010ec2cdb35c4da60ebf3aff12e562225bf3d25240027633e4f4b2a18899f6fffeab2d4b0cfe81804d678be0c85e9f7029d4e00613d16c9c176e77b1aa26423bb037cd7cfb47ab706f6a773ed0275974a9657b24c7ba860e6727a8d52281ce868ef34b7517804541eb0fd2c028544e52aad0b592c530631e09090691dc4b7e312ab914e359c22d0fece0350bc3087585c1f37477d74272f7b1011131956ffec127e87cc89d6f9db5c4d18e6b666829e9b7e1bef9701d3d296f37976d3c233ce5d2c83f960162fbb975103daae70bce7e7f14516f4d60fdd75b3b336b4b198ec62284445fe35dc35a43f7c0032a8efd1f8bd77d0be8dae82286d34f74e4d4a2ae95cb340935ca3f77c194bb377e3d206eae79f2f9418fcb8c7e75167b7a2c71be6e7a6a2911825845452d936b78cf0ee0805c682646ed5229fcbacc5ba40b5a0d2c3ff2e9c84e8c9d434f6fe3e037279cbada3486e2ae9c8cabab40ba743da50aa224fc424220f55b09172cfa384531865a21971b77e16cc0829f304915ed71cc57a0fa6f83db3332b35a47c7d700dcdd66cb4404f8b78d35d5a7512bc84550c7ef0023f05ad5cfcf47335855e9b92c8ffce3f0e5b0bb0ffe1a46fba533050d449a66b25441cd40d77df70b49ad8720aee841c80cc4582e23c9aba90363bccbbf74662e160e791a97c27ddb14fdbfa08fd731e7d59d78886fa8dcbec05237acf073e08a06a8181af0ba6394cee8033b13c53fd69fdc7c654d3c1b049780a6cbfcf9536df55fecd564869a15c071005a4bb3cba1de179b83fc94deb17e7e0ca380b1405112ea90169ef477509e38c02afe13361808d8530bb47593fd0a08c20a56f87ec2d747a5f413e98f8cf85081e34d2b68e054d47049fe0c28d0003cb8d189103322e162b1a62181fe0162b7263c9f4c6a0f6466ba650f9d225a04fb7e076eed39aa674738278e7900848afe6a2a74cb1d621a3d00ef16bbd05a9043c0c69f5b1fa3abf8ffd626a1deeee55ebebf6b7b697980a11bfdf3b7691774c762b5da713871e4a0511370eef22245dd8d1800f9c1de63845d45c957fe633110d605505f8abf7e5e494b8ba2f9a7cb21a521c7d8dba78ac17bc593f93ef77b97212a642a807bf76e13ea766f4633d7f6d0bc2e992804fae0d1f0fa4c366fa7654b497dec8c455c958c8fe28d5d06dfbe3bc53719cbbded2503de9b3ab8f9ac4714564152ce4624ac2fb4a1fad6d9a05454c6878515d9b2b78da9cf4c85cfbe79cf52b57534a49cb970be8a55b167d8ac00eea5389bdd463ac39a9680e506d74c5c47d36720ac4891f6630824fbec1f70bb99b 0 0 0)
def q82 : List Nat := eval% seedRows 256 0 v82 []
def v83 := (bytes 1116 0x88a9cd6f078438589e7d01bd56b907000fcd6d9f67a46bfc646894a3799fbf8af0ae58896a0a132043225f4b398e606c539a1bd68bafb6a95e938cee33dd85e59b136f735062e9d94817c90ecde97115e3dcb714366d0f50c47ff1918c1260a798068833344269102186ef438adc2cef3db353e2813c3c9409db2fbe4ca9f68b1f8cb5823992474c95e176b759dedf862744a062206416faa557244a0c49b7213e9fbbfee3f21361913b9f54fe18563cf031057429933ed5e8ed38d3ab22f8ccd29c379c52806b3fc04bfefe014db0cfa566812fdefa1c86fe69007b11e981214773af6d8d4cbb84b1c366e4e25784819f056e1da740f233b33b14af16f570a969a75ddaab4d7d8546ec1f8654b9982cf982ed24ca746c829a5118d14b51a842426f0779cc36f7361b49d7936e1aa65677a8b2ade4e402c6e458e2a41b0cf1a5bba5cc333c3e4025e2a06c14df3447af2471e2c25b12e1e94eecef30cf30f84cc2662423fe9623b3411861ff189375326bd3fca48204f684646b4959d458e3b9a1d6e4fe9a8a929029ae0a65b9fb274029556dbdac5b01791df24bcc7018276b5b455b0c982b4f44248c26c0e1a5e03cd21520ea52f92cbc2558df3026d1d47e6983d2598dca2758ce3f73de96b0b803aabadb72832fe15af0cfc823a15bc72c3023b4fd6f7f1eb6b6d4f53fb560104cdb349159c56810b0fa3523aaaa9134ca3a8b86b6f0b366d8813a394361b2294a2d59052b6efcc3127f1b507974795b4621bf151a8f4ce7ef78a2732452afcf5bcffa4180674651cf483446c9fcaeb2652003d92d16554a6cd03372085782e5a60c15012355cb99fc24b59be725e762daefb77caa776274842a6a9aeceeb104955e9004b477b40cd0b3e506596913a8720565f219f7f540988909bdb4e9cb49e3a6e6865efff42941e421288dc93fa232b0fa650a44be34dfbfdea56aeb10230675555f5cd8c791eef22f391e2c44a095c8f064a5b4b6fafc9b08426f19c661d1cc5c8f5ac1f81779be2d2b19bfbb272296c7879ea80b7e7e4fe3be0e25ed81f5edf78f9941667e0f302fc359bc4b40fc5e31e98ebad1152b4e20017606a4ce5bbab668f9734f6067b805b6103fc11fec30b6a5f1af47c6bc98981b8deb11b3d5e3928991e0ff18eee1d9538a3647cfe915c244d1639bb5f2fb149de1a9471811459cb56eebcb996fe1449a25656da87d289676b6ddb9f8ee920b101d24cfc493bbdc46ff5a1433a2051a2daea000f6510adcae38a15d5e24e8667a5e08ee1c55091020f302c96d9728303ef2bf41beb9259c70b8d83147cc513841c8e0dd300e1999083d51bd14147b3f90f58b08fb17c3d3c0ef85ab1fd33e6915d182de407ce90d79bfa3541da9c19115d8faf49ebe159c5824b696eaabf852d23b827955ad2f8b942f0df0855fa547f6d2ba2b88f3bb8500d7abfc4e7abed8c117da4 0 0 0)
def q83 : List Nat := eval% seedRows 256 0 v83 []
def v84 := (bytes 1147 0x12872c2f321814a1a8c1a83acffbfafc6ca9ba484a2be4c9dbcba1d8735630ead6dd12c8bd971cede20c03586d4ffa507d89bc150ff53b245ef8ae169ed90113a0c6c574ab7f6a8f44809984c48e674fddc22d4473c49628764290ac97a688c6c6ab7deb86a62946fd6410323e3730269d686acadf5540f4ac64775bb569d8b3d184d27bfe301491cec5086e404d8e69f07b113b34b2b96548ddb3aeb4abcc4d2acb3bf977d2e878842c8b29ee55755fab509cba77ca87a68c904aca5fe5f75b76b4118a73e92dfd2895cbca1ebae67e48b2363d75ef6b4cb3b307d1dd75b8bbcec038e48cf4a4ea454dbac0dad4a8a6da2c38d354f313780a572155f6bf7cf6f561868c9855a172223042a28d58e4ac440befcd785c79e22cce438ae1552ed9b90a90950aff4e68ba065397de62b58da57089de70903724538fe616c2d892b643a0f777bc74a60c96d450598c55c5b6bd2d3015a354f9b262bdb9ade1bb88fe1ef135f15702912c33a85acdd69169f9de95bd1309bbbc2d2012ec16164f3634ed23b9f75914524b25458a6a64cd1f19272a875511bd452dea6255a7176224e0db9a035d54cdaad045305ce6e0f5407ced786fdcb0e36c134669081290b485dac4f8f7b43347733dd0d9b5aeb20cb3bf2c1e607cab78e738975ea9189e00ca19573e246bb4c9ea527141fd476ef89ded567fe7ec4dd02936d3ecf36dd41d1bbd9ee58905248c9da52da4170c193dbce8ce22d777bf3634451b11a04e451f33d07a2120cb9acf30ddcf12fd3e7de6d430e979e5af23cbb5cbdd4b2e49a7279744260b6c54bc0e5c8d101df18d2b0c5740117be4a7ef4a8a65e824d17930a1a74e8f69732f032ed471354df7847fa833dd61f03239ba7eeb698e8a52a7983acf881d43103a06dfed1c3973d21b7a296906101c6102d3af00519bc3d33c0a98e159f867696d3ad0e0fac9128954b2e3d0eb9426c3ccb81974d03d7fb1b6774ca14356da36a91d613893fe6cc58289265b3981b3ce74ad24df14d3ff9746be9f748963e79fbb21463bbebfbc92332c47156d66fbd4e6dd2a1b22cc7d1df8b9a36f081dba0896d3c8940e3a6e1a442bb763c4e947f6042e7fd095f429186b1716be89dd9901bdd3ba76e9912637fb4d727afb587183610b9392239b221b2dd44d599f7e21f85fd7f58724ea6f664a4c64fd8f85d13f32f49e91813520c741ccea503c16f436f864d70bf51f7b31f46e9be843969dbf9c22118c38008e3a1302e9e59f233dbec0b989e6f99aafd1605c6e08e593f05bc75ec3310e6241baab9859c28aed6b1b1e174759735c3605ecddcdd598011a55ce0d4f223882b48cb42ec7a2e1584f73c46d14693f2bde8b9971e86b9af60852d0be66dd562770cc6daad5bb6c3a5c40df4899cdb39663e026490341bbc7dd8b0171cdefd846b6e26e75b80c232f82e85b2f628cd8830e8ebf087de36758703e9bdfc2d4a78e859c2f47cd726aea9df80f1a06382bcdb6 0 0 0)
def q84 : List Nat := eval% seedRows 256 0 v84 []
def v85 := (bytes 1154 0x6f9af9e52b52b26ff234ada0f0d85c10e59c9348f05954591277cabe1ad0503a9f4b509c5caa4960b372dfb2e46644c8b9346ebb4520d0a984b66a27bf512677e25c4260b1a1f547c13816b3948949066b6fddd90f5099766dc8a1079170ceea21de94dd480605d9e01a9e3cb62aeb323c23d5e3d073d36bbeec735f517c987fba365c900e58b1acf79658393a9c2c24217495e72ccef94543a2f46e68818baed132ff3fb239faa43a671b94e8b702a6b0a888e18df592fdfb71ffc6fbe5edfdd2ed9a7c53c60cc14fc5cb83b9086b29ac37f345746cbcb2c446f11278b03ea10d41b879adb0797a613bb8278ff148c84ae958d0dd508048f42c3d66d57d29cabf11e7facce2c145b1c7414a3e63b525839f1fb1e647c6db36b79d876393444ac0bf5892f2066529512ef42171e78ac17089ccf5932af27b5029c3b0681852e673f359a39cc23434cd7662075e8a62e7cd39c141a276492b2bdc152f6f92392208ad31c6e354f462830f40d7be191d51e52ccba7c6e495f64e49e32068a1de20eb19a511a49acb7f6d0fc484eb9f11a5afbcaa1a42376b6a69671376cef667347462aca2589e83755f89eaab264194c17e960d2ef5c52961ec9538f90347edb6f0f057add1ac164e8fec9e3b23500a67ea90788d13a922ebc2087040ce2becfce0fbae71211b585e6a84d65db64cc1320f1ed6aabaf65fafc6d0830d642185d51c7a00034fac75871c37f662025bd6ef223c0cccfec364823d46f9314c58bf4939a158ea131f82b0f75cdde5ea0885e3e6d37e6a9dd52b1123941f8dcad31c611f53198629fb9dda847d9dccbcea385f7e826a2ba46a347910a027795868c17366aff576ebc62cd68bfd4f46286f9b05837042dd1f5611ab93c177945a2e317419f9ef489a4bc4aa6dc6e42a779f5a7755e280e135345edf9d5e8773add36d14813d6daa9a42887a1bf874459ee8eb2ff0584c5cee23edb30b34871bf122d51186ea5114fbe6b1ec6ef9179c20f7d9c4d4b275302ef84fcda79ec66a9c97245e39c2d5a643e270c622ee77a32bca27d5d11763714b54c114bda2a39f92091a6e9928e2d0e88f8333903a7a7174d471d19b2599e728846da0baa83f907ba2e08648d963184d0a96ad1d9831d888ba377e92bcff71f45d3e9f34a1b32d5843b3b953309a91c8604feea0894db415a03e257ab7e9aca9ff957970a3c8334ff705648bebdeede17687faaea5e8dda144dad910278878f2ac1c62eefc95c68a6a90db1d8d3ab76b0028ec058717f2c26d6d4b10ec212b65604b52f7a89217f0def45d333e29d56d7ca7435dd948b60220f9814b8c88dd5573493aa159713775702a17e1e1fc85a989a6d5a88554397449fa771dbd028b5b81aea2826d8f4a23c0c823cc20302c637cd6c1cd9de2a68f2e5a1b1d3a0ba9811f550f549445ab76d4e7f00498f6af323b32c83d87d8a2c8e57e75fffdf194f576f428cb73c937c85e871d48379f959c903569903d7dfc6db67bf6b7c 0 0 0)
def q85 : List Nat := eval% seedRows 256 0 v85 []
def v86 := (bytes 1160 0x3c87f0c1a0cdfd319adc56125826070e1a93302259867f9231f5cb3f7c66592e451acbcbcafa281372d30e67dc8f9d37845d53aac067e02af6c2bc34ad0d826e04d398e109eff2b32313a317d9ef2addc8b4943cc4775633adc69e81d46aa79cbd404c9c50d2c18fbc881c6d514fe79702a40f3c9329014c5085e93de4b1ab5718e7d6bdfc5d16d6cdc19fce0907a0c4a5e663c12b92f4d3914bc68307ff17bf78cbd70526d70226855b5826caa2c8a8dc81b20790d9d7190a983e37489cd0760903760aeb9ebfadcdec1b92ed3baf92b9ba50bf99297b70fc7913066aa80434fec76eb817caa9beee96ca639bddb53a8114681d2ea3682d4c1b43741dde153a20d0a808331a2dcd83c5ccf4701dbc1ab7700352d5b45b9c5ead5d2b95dbe67b7983765321a91afa7eb59d24fd93d1be0e2c4ecf53fff5a8d035669f5bf9dd7c72f7d3893b842daeda403f3783195cf5f4fe5c4417f427a01bdd223f17036da3fd9dfaab67bf0a2a16352ce43d368b883a366ce9d8d48d64ff764ec258184bd90649fd74fb9d8373810c83f7781b0ccb38fd8455bd4c61c1c97824ef78216b2eb786d3f662da3650fb0985466f31244a72314a6193f96ade8973a3433d4e379eaf77872773ee6e049f51c554f764b7ff926a62a101e9a4c16437a967976299a22d9c3dba0741913b5d26bd255572f5db15aa8b402a2fc498c2f37a4b6977ea907f7e56bd8470eeb5429638504a2f81b5b831be2a1eaedf51d1557a2998fbf72c1c17b497b8ea0e62c24caff6018840aff2d170a7fc260bd9bfcef95ba76a8b9113f12196297ce5bbee4c61beefaba2339e26432ecc6bf67c89938cb338f4556ff00afb9e021f4166d63fbb2aa1f12b76cf7b1dea86bcc6f492f03efcb0163b3887cba352400b99d3433947b9f309d466aa7f5befb0b11c9638dbf1a79df0105c80c4149961523373b7617082b34a977874faeebb3d8589dfe65e0442ee89ce006182ad567e3cf8b1e34b067229c79bddef89b2b87fc3bdab8b1a5e810e92cdcf2713f6021328732ccba91392880416b6b823d5643c93d8d3bb7ac65d2e72f2a0a57780e31e8979e5213ec3061c81c2100951565e06ed98ef0f7fe5c42bde952178a01fae3c7712faff44383dc0363beb0da9d8a0a4cb923731e14bf60df56b5812d7413eb6f0d7e06c5c953ec8770bf62dbcbb90dcda39ebe46d84e8235f2e8d2fa83146d7596b8ac109ef63ee0c9325172f9be8d28c07814b7dcbcb8c968afa99073190a52f7c1e94ff39fc901084e90254e30b1a9883e754dee8ac22c1ba65215b960c02c1c18132ba45da7b459c865e95d6c034b3f3579712db2f9e72ccdfc0690e45adc2bc7876294e1f63cce7fe488040af83b40074b38c0b16d44a4d03a94ac70aa9c7cd2828af24d87f72632ee77f3ad63ad6cda3aca14dff16487007f61c4146140c6665ba9a49bab21b6bbb729eaef6d3303d37c16238c0c872d41cc2671cf7520f4f8e586fdb1 0 0 0)
def q86 : List Nat := eval% seedRows 256 0 v86 []
def v87 := (bytes 1148 0x5a3cccc206ce60b5ee8c11aa73678138438fdd3f30b5fe488bb72f0de7f442c8e376cc972991de77bfc67d47515bd47211ce1ca10d1064169224d99ef680714b8a0801191a8b0dea9213c3a494cfd7d890b800634725b8fb4e1eca9579c1d03e6f3004a96ad19f9589d55375b9fda04ab0f5bda73915e8c132b9a41c469ec6d99c3256b5e83bed70852a2c8581ef1080888d014a64f90eb38edab9b51bd5d56521186f31ebbd9e0db00c3e5fe373378e79757a53032c4cc85371b5532ef1db685516e655850fed0a5a38ce9372b2b52fe07ea752b30d61a4a0523fe4a15726fd037498da68ddabe070ca5a0f0b0184bb585a81a208733c86a8f2c8447350c5e3bcc734519cd29b286aa5c752c483cfa6fb4f89dd5aa5cc173432936e0ee56fef486f3098e600a6b313acba1d0e035f1f8636dce4180275adbfbf9e670c086a335e256951b597f648cfc2b881ee6abd87f2c6321e0ba9f160c9f95ac49f1c6face10784429361c4605a43dd3921813ac7f921a43ab2163503a6fd88fd141dab9c47edffbfe415bba9973e15cad9c7d088253bc55bf37340400dfe9108381ccfeea280d1cd26040dd58802801e8308d9bfd462d3dacd31934289bc9ed008420a0124f1be93ef4cffce5b67abd22f457eb9840fc7321e6a62c59e4aad8f792f1306848dd4569c54b8d0f20def4795cf127c525f44b5ca70ea2ea84d6f2f03b1c5ec1099a667b1ba5dafb9a102fbde0472a92879616022f0fb04ea897c9ead79fad952e2f21ca6e4680abb6722ce57d2448ac7a33ff470d9ff23ab1f544c662467d1acb278b83e1f63627e1e348fd22383f48c7de8ea54bd7039c8052429db7ba2152ad94d28872b2ad5e462cef57106b58d67729dfb55516527f602bca3975307570f6309818933fe62d0a7a76634e35a07487bf135f5b785deeedad8315415e5d5948bf91172f04933b28c39fd75d77f8e5876d5324b73d332d12be39f321dc6fc62994a3e8ff598e9c9d606459271be2a0d0a7a49c8d212bf459487179f4d40032509a310a3b6bd09213d8e4f31408d46dc081519fbc415dbf08e9af3a090750456429afe991cfa294f9f4e8887b383c09f0ee2cd4113a3d481dd662ecd428d6c4d394fc4ea33a09ff1e56f7808930fddab69b377369a36104d038beb50b950107d1027eb9bfb622000c07faaaee52543c1c30fa21b66e40e719ad9bfb6b385c1267243bfaab4f9ef99e20d18a6224bbabd80d935a6690ea845c940285dbb4d5b605838bd117e091495aa81632e2404812f9807e09ed9562e887d1a78ed4b81a2e530285cadcc5f9538cf6230c85bcd88505e9aef5bcaa3f39bd37f465f03b8c1b69e02394a3edaae186968a838708b25e6cb6e09b9faae323f9167e5d1fa8eab64cea82eb4fffd0cf464d0efecc5690cf6b3aecec8c529646c57ce9fe094d234bd92ecaba3676a1e6a356f828dca4ef951750df89fa 0 0 0)
def q87 : List Nat := eval% seedRows 256 0 v87 []
def v88 := (bytes 1179 0x1adbc75c2599026a2ae82000b6a5cbc26e582f70dff5146a02cb6f74a3202a232cc6262942bb6077e814b4a17e6a1ac7e76b8f11037dd7b109efc2f05845225429dc603f00e7fc45c078a8d74ccd08ba7410c0eed41bc847cfe7c04903b3f1fd500302b8ec47b244fdede01a29b8f21922a3e1867f16bf675d590449714496404b50d8dd57379e59c70cbdcd9dfda8446d0c9ddd4ec609191fde66fb64e8abac06c4d54e7d49f1251005363a1a1a9c332d4cc83cb1816020233a7d948c625a52df7912248253a504a60c8a2548396bd740552fa6d094c7a969721c6197a99e87f3101c7396e4e0f2c2004c22ff5df5bb91afccdd1762a5cee5b59574621b0393c574003fb3b4c5b6536469a99743cfcd00230d24174acde1675cac034c18aac845f1a1e006d6a621daad86f04f1a76bbabcb843e89d0aec59b62764e72ee24408401fcbfdac43b1b886b3a0431aa39bd7f3e1081065650f32eb91cce4b229fedfd9bb27f307e1c75a76ca01d83cd983728905e1004edfb2c28631ca309f3b3e72837a9f2c64332a5c5667839919530c65d3b595cabdb1e6bd7850169a1c085e461731b455cdfbcf809dcd6b72a8d6de0acd7f808c3ac3433b7404b2f1bbbcab57ca3b48a08585478cc4d5a247772486fc07acd9e0ea1c7d1a538c396299ccd0b741869f2b8b22467665cd80b47dcd2388b60f38fbfa9a03bc6e19f5ec7d6cb86d5bdf735170f3e7be08e54cbec6484aa234e943cfccd2e07932915eba0ed3cbfc231bfe4fc9ed8a07b4139bad71a9aee2299adbd2cf49da93a15be053f71b3070a89aebfba801733f737d8149db295d2ede68b6ad996fa5ff0713334de842deb2720ad08a12204e4e4562348a10c07f18b99194ff574e1ea9184981d75a0080b79f2bbeae3efdca57c9c76678d675b600761ec9b75a3a26cc887a1a6c1ce0108d57090fc8cb0afec0f9a103ec2e56ce8565d48e5432d6774897f0fa1ba4f8fb5b86b273c277ea8b0ac2c240707d5ee9e854ff4a0a1306a9db9c9941823be4be3bf7200029bd2ad7f058031e1ad0952126c08d8f25d71d897c00c252e9ae589bb34db3c96cfdc400d169573a23d41a2975dda3116d09bb7f034359c931b817d01448539d080b14730c9392a74f318669d9e08dfb9140f6adfb16f81f6ecefaab0cc2303abe45e363e2ef66646e70e05521bad55f04fd5316f02f8190959be496af0e0578fe1cfc6ba68b47d39641a0cb2156bb566d48e33fb9e45335b2dba375eaa4252204abc877be1508048d8cc4e5df072241f09833647daab4a33bf785e05d17e0ef5287e353b9761c7a8c52e9abfcf62910ff16913f496740cb3f7740e2af7b86a3ceb9f8544c31101dcec089e76e22f860529703c69dd827d6101e38723832116b5af14f303dad442edbbc9881bb8f3328e6e12188c84972ce9489f127504d6bd4f30d35320c2cdae71a3ecbc7e6dfa2c86296a9be30ead567c825688a0b877cc4cf977c9fa033f44548194c4ad9c964c64bb5b5b3979b13180e69b0df81f1a 0 0 0)
def q88 : List Nat := eval% seedRows 256 0 v88 []
def v89 := (bytes 1182 0x24c8a15c813954dd19c8906db2be3c0b08efe90917d722af066b24821607b92ee79eeda7884f70f7e22518209e37172263edf2ea3dadfb8a0a84bbc09546524e79b34f4fdd41e5365131d53a412893fd75c937764a60d1663485a487f22872aa13759ce1ed22eddfa94b4394ddbd5002dd50a91edf5147a3b772502a4739395772da2d934dcf1cd051c4de62fa3560e20bcfbea7b9dfd4cc36eb0f75a09f63c748f644e716729c76ffbde64794c828383b716241a12e3de83e195ef15ca5b2b629fe8d6f49fed6677801b762e263bf65981ecfebf97f9110d16111c654230a0368e49e0b03c914ed118232eefb2238e853c3dd9b62df2ffbb2f1f2978f7ac160bcd8e005d692a4c7b8e9cd15e6e34289e5543cac5660cf4de7b758ca1518c06b71f9a8e1f7ce33764cf041e2168831648e43c9b040813048b45c63e23cb97cbde5dfa35af4a5fc944c50b5af50d70732576516a6d5b3aa4a3c2897c2073395044d2e6165a02a29ca0b7ba77e4a4a813e04b6e3aa04dcd89ad0a4cd2b54cfe12272eb86715342d9edccc303e37b546caa3593f65dbcb09af0c82fbd93590d7b0a072080c1bdedf4b7b594918626ad4e6d3708df4feb672b871fd1920dcc3dfe5a3f011a776e6bd253a34a6b2ae414255a2e2f6eef0a4629d3115c1d24b49419630cbabc4e638a7c5b2df2bda861c0ca4c06cac82f3408ed9b6c73d480f1d9b1dfb542dae0405793b46b5fb0640be6c7856ce473ab6d5a8329da9dc585933bd76038fb4aef6a208b191e90405fa569c51678f2515049f04fa012994bebd0dcf98ea53aa090198ec0dac5e786f17cde1cef314341de9e2da10dfcb65e8d87e39ac0eac98cf6875a880be3b9cc2d6372d6c40a859e79d63b73c8371cfa1adc0c059a6b0ea5dd1a307a419a39524f52a2654839a0edd40a79ef187dfedaeb21d5c814e4ba86d1e85add26d30059893faca9f9aaf84bb9b8f157e3ec9b1abe1ba1a8b66e53af3387956fbea3b06aadf961c9cc7d600d07b9fc050f6eff4fbfd2a344357880f5fe5eb35f3890f8eba3b1f695d976cac3c1ebb77b47a7c0459ce0bed29ca1ea161662ee50ad4e034ca2d534c4c0062d26ff627f01d2c996060e5e23d3ef7e1c99e625c1244f5a2c97bd2e18a29b279b641dd6c6f5fd15509a2d2b8252b3ccd80a657557798bc7577b443723e0e5f13023fae6a65135079d0f9b6c2170f3af637d56943e1ffe1e5151f73ac8bc46abe377a4aaa9c42c5ac720f9d01437b996ad90245ba932b640ca7e74c27067af31b3605d3cc4faf031e68f1a89ce09a2eb699d1242ff2a59af327ceeea1052bd9275982fac3593c405d6817e4ccaa763fd761d75fdb3638fdd453a3891ad4d3358f489a60554e64af11eb4a33ffd8de6f1047f3c77ce55e7951899160f49acd67d155a3ae884c7f520938002c690d6e6867f1c6a1b30ae5e9102fd197b7fa38dae59e4d3160f945a9f56c515ab45dc270b5495ede8674a532c9d11debda0121888af6562c8ede9193c702b8581da304ec4fd13 0 0 0)
def q89 : List Nat := eval% seedRows 256 0 v89 []
def v90 := (bytes 1151 0x647e9e8cffd950d74e0fa42c449b5324d26f3e045a281467256de3fdc445c5eaeb8efda82f53f720f64f747ce50802e99c99a03ce816d57d82aedeb8ba1a60c4a21afd7bc10bf1a9466b9953eac521063030ceefa3871a3f93212122bcdaee345795e1e7a9ae72bb3016f1b1314756a058fdf1b8df3af8559e6ea740c8ac8e05f94de33df0ca460f10c1d82d6a6dc1a2246b2d2580e73cc5b921e04f78d6823b336942c6d6b1171b0336299934af93afd86608bbbc2b4c40acb78085902e5386a027f79456e40d9412ae6813b8d977e8e724f230c3554c3222837ff437d80b036b49eae87f6dc7a05178bc1bae07b5fa6e24fd1c1c1b77383be633191b9e8711c6cc41e862bc4480d5856919da17208309b7b570b2a7be0903973225851d523fdea0fe97e25b5abd7c295a17bc1c8a4465deb6b0071766cbc4821047c26a7734267e99aeeca22dad37f40101d6f2043e54fb046130f51a42ed8ae4aef6e49a2fd51eedc29791e08498d9b53b103a4f7addf5b9a712e5d34a9af8955c9018370f0392470976cac5eb2f7fe17c2795f1a301467b106659454b9386c0f34273e4374a070a5aed3f62d388da45229fd22ecf1d11fa871e3158d75be40d6d30a467d76d52d581c4e6ea3e90b7d106c9436a47935f625c3c979ec5b5b2daa73b2cd8344c782ecab28280498e81c5515f79beafd2cb4b71745c0531563b4c95600b133fe3b8db35bc45514d6562ca654583a3ff356de1296d56b7abb90af8a133cacee28d7ff67a95f2b9b91fb237cdd3f2073ec86ec6dbce84af53f7a606fbdf62ed9942498d83b8e553f45116e3d719c168c580e64ce5c8001bd4926cafb9876fd186af12174d424e015d0f6f4ab1435bb4b447eb2b02716a4b706bb2cf353f87acd4d6aebe9ec49e0389bcf7082c9e7cbc1da86b8168ca957d55ac6f53ce64fefec2756c588dc77897071528d1ac18ced1724d447078f86e83658d1409754288efe5b53a4027be1b832588235042e5e2a6293f1e36d4e7529789548b8fcbb06c100f9b4c0a690cfe48deff50bf2125f76d48f1bf4fafb9e2cea333a1da82b45b431adcf86313d1bf76c3e3058f1f809980e734aa5e3886afb55bb849c0c9673b58db15d80176821520e6b6e0d3364075ccd1db3027f5df5f379ee961633786907dda0493aa9de04bb1c453ab1464ca6edcbd5fc9128c73cb67aa7a41a7073cceb8f3c9a7253441edd189cb760837756a10282b5634cf4a7a383f290154143c29d3074bcfdeeadc0642f15eb73eb9db854ac698fd041101e4e2764a5e643e0faf9b211a9dfb3bc17e2a9f3b904e1e109c8ab780e36ce81c5aacd49f90f8d60a8890673f745b6d6961152e5e7edfcc5a1863acd57b457019717244eca621c0312d40c0de0f2cffbefb7b4a91bc7653b3f2864f8b9c44de64ea6f0310df9b352e3f774dfb2ad0bb22e496c02e5a1711d67a5a46df96454746945cec3ba670b792dc3d5196379a8ab31 0 0 0)
def q90 : List Nat := eval% seedRows 256 0 v90 []
def v91 := (bytes 1161 0x77738dc804846602ccbaa4620e4c9b23c1e97bc33f412dfbe391ff8b52cdaef6c22c0ba86e03bda4baa6c2c79c9a611e5ed1b6c3b925065a6077d3ecaaf9dbe0895910864e9a109affcace73a2d14e4228531fd6de5b68d5a6a2c6ce04ec38bf41c8ae5bf00d81d687276371e5471e36c8f3fe902dc74712e9b9e04e5929d94e43e051d8f54072fcd01211d18fa4ff1a93e2fa0edc3e2d09f142dba6b9a6e86495931c6aef16886a3d76c137ab02d94765d6a630b637fef960f6efd46eb19304e3e4393818c8f4457b2d78e98b55284ee239a4a68d4be1f8f0dbc983a1bb35f00c794eb7936416cd5f9b9a4b396ead886d793984bd1539d87aaa6e2ee9c2594b55f86c0a04a493ece56b3de580a200da752c564745fd0795514c1d948279dc19fe0023cb3004d06494378ba9e0f6c65838f03b64110c322d37acffae4d882f1c3548266f333a767bbcd9733d072753cfba762fef309bb3cf355d0935c30bb5efa9197f1613d65b72e18826a7a439ae9e05a62980312172660236599e4d4f454f58bffd4b3a4eb02d55666c6886b2c7e25d989d2926c1d214e157bafd8cc664bb57e442d1d5cf2d64d05e8547b1094ea271b512efb76498e9a1747ae27c683719443f906daac268119900e00c0a2f4af7905721ad59b2ca3843d22e02f9f6b8a4042fa7895cd32d4dce476efa19d28625c584cafbf51523423d836a97ca303422514fdf0440e7683484a8149703b87ee7ad80a4aca34c97dfc50bb30994e13e0733716c824c3a270d849227fb936a568f1e64c6cf31d6e162dc21d7b205f5d3e008569bb085146c9b3667cf20b0e3a8528951bb72bb3a3d7e3f0c4cf33e7cc238f13d563d14d93bb103c2d20e12eba551587a0a24fc1e8d24789377f0ac89430dce28a6f518654b9ee5a8a48d65ef144d8f6605b97f4c48ea1adee62b0e37d57156ef48dd898e62ac4d18b28323a54f0460db197ab05b476c71d3aa9e5ce3083773a5ffc2f1bc31c3054232ddac26a92c86a61771462a08a640651b84c83530b8068268cfad5b8142f0a333763b8e71b0f6c46ab31be2a5bfeba0290860dee8177f15b01e82f2434d44847f0fcbee03b89159fe0e7be8e599cfe88d5c9a2d46b23fc67a1ecabc898141ad3cf471382425373e53550230616ae66215690fffb51146a0cd01321e6b0c074762aca0aa0b9b06f208c557b2d662c46432180e0d14343aee95cbb94849cde075f01b00dc8e1aac73c420d8bc7f88a181073503fb77cabd63d1cd230cdd11c04a53df3575a501d3ee17c27042f5b2ddb2663747bb3d81a73344910118a7657d14172b9c63c8cbd31be238cf84af7e04ef32cb82ac9fa5f8c7b41946cadcdc115b66106ec6fc74e4c4c78a97420a68bddc9d7985d2396cb479207f42df243b7ec5a961e8a8fef479a39fb712e55669984414803d6ec1e9002f190953db3d7af135a813e2480275cbb9fd8c2c33b0bed61e9b780900ed36b228b064a8a9e8ff34095542c609bb2c0cab7b277e03e3e3f367664935585c2ff7af191dc 0 0 0)
def q91 : List Nat := eval% seedRows 256 0 v91 []
def v92 := (bytes 1190 0xb3dd027baa67d86ae37fc00ae83a23e5dc79aa2d3cf4754f614f6348f3aaa7ef182b1eb4dcbd678c15b057473a456d486a39c337f3bc3e73c5e22aa6f950f231889584a575b59f2fc89a9fbcaf603969f8fb46bca6932ba4d7983984541b664d242e76ea00dd49a2dfa1e87fa9bc875e1a483709088613f28a761887156a208863a5c87b8cd7a870afc3bcce003ed7ca8144bd8e34dc61b0b74d7c775938ae3392c1e578b90abc92d1e8774d8b8c836405a6e46e0807a936ceeb726cafda17771d5a354fb8413ba79a4a8b9ae467bf61677d3a0191fd9e2effd119e0dcd3515ee4cb0d0aeb8cf85ae1bce5791bd0fb8afbdb65a1b98916852ba25780a391b27f2c08c097e6ae83289d182a242f968c6babfb784c219e9c109743a76acf6340beea646229b786a700a6d26cd1a7412fa870667097541cb6aa76385e414f4035c59474aa5ec28321a7efacddf482c4145cf04d6e51f4c6d4e9561830f3a8e4292f4e4c5fabe5069c9ea788f06302fab96baf095d4be8ebd9b718ad8cd7c8a2a6b305a2109260a3f506c159b2ce5657a0b98ac86ce6a79a2ce419209671a674de702ee9f7789f1d15634b20539e5887858e5e9369df52823b2746b004e334d6b56a1532ff49bee52a57187ed85e1f3278848100b1c7abc3544aa6117fdad83168a1e838e394f0d282b317dcd2adc7c2fd8c7b7a3cc94b9b2c574592507503f91918ebc89fe7a51baac479303fcd9f72eaf7677e3633a3ba1a8e88524d1b1b9c89a4a6ee7dcea2ad6e10ef394164f38da0186312ab899543d5a0d215542a693760be4c852016c0c43e2386896687419419d3bc008aeb3aa4afe85be75612b9a3f96e49930f6652cc2738362a061e9a19dfc0d72f51d67396a8984f7ef0248a22a21432189331fd72ed19787ea8df761df7a1de99e35fd0096636320b9e0e1cfcbf1dc08bca7691f1054eaafb09db05e656d0d924c07b00bd8bcd6cf5dddcde54fbafd19844f7d29d911d2b8d48b990f72341841ff64156cb31ff51321411378f872cbe373059d80f862f46c2d4bc87e8a7b469469120d0dea8652a9bf078765fd260e40903daa8cfe5b659bb533247cbeec9d0a6e5ba2e921018c7ebe1d61e9ebccdc037c11923bf4cfce1f7dd85257aef8b50666eb45ec9b113209407c7d4d23b413185bc8fc9036489071d47b9d934d9b326a0154c2241e20a31fccf5e88a1aa1ef518465c7d756c63b9fca1ab185dfff0de7eef4192abec34ab3de0955f423f20d2287623f20ba06d87563d7b48eca4cf583af5c618e177305693fb65286bc26f5d253f65288b980e45af947c6582aad3059006edf53eed0f33d585bad4fafeb2adf5c30c46e77f043634352ca4c67ae28cd5100256a001cded8dba7c3159dd7589c1843b9214074dc7da0789ff99114a49341d60a9971b5ce831bb80aaad4d07ba37bf3404d14a5fb6e127706accb77ea35147fabcce372791ac7b5666c2c914e0ba18057d6cd8e9b31dec05484fa9efbc9b6da6267dc9c9a73162f1263f6e807025afd4fbe3657f18 0 0 0)
def q92 : List Nat := eval% seedRows 256 0 v92 []
def v93 := (bytes 1222 0x1162b3974912ede7f2e64bc6690c3b4bcc699e804d37a6438c1f22bdb8cf9a2f66a3b0c802b7edff0313b993ebba65ca2618db8236dcc17d70972fb17afcf23d7bfe4c418160119c2a7bc433b5e00247737c00d29c474f4995f5ffceb1b8abe88abd22322d50f087de4725ee3b0852f5892ea6d8539b28c064ca1c6502020ff4b2ec6789578230d2c751bf329990301d4d00af148de7a480abeb484c178c301fed59a7350695140185da3e11d186305eb152f497a3685a1f85b3b23979015aeafd8bbc803e497a446bc998f6f4b4c903dc39d212f89ed8f48d6503ffa5a006e777143e13f304c15bb2fbaa19d3b6d966630f8d1aad99da8afb245387965657878093d3722fb6eef8137e38205fff2e6e89be46f0366dc3c632f3daca6ef179b97210493ba232e53cd03442ed2166c3f5871348872efc854a69d5bafcaedafee7cdddfc98f3526dc8aeb591778647241dac9e264376297317ab8defbbf8c48c2bca2cb0868f82cba1626f14ac179f657d8cb2c7ea3196d45969733ca60711e4bd74b5a8549516c62ed081235c1fb0ff55080c3fe40a56e0175d4f32545ba258a8d0cc8ef33259d5440b69b8c59d2070c363b03b18eef5402d975f3cc52797c432a0e76838253c6c412664425f8ced2cb5083e2d7601ddf0a5e8fc73bfc7354d5e953d263e27089c7a63b8618f3cc382ac6a82e31b93457ae7da91db6965b229fbe95a4db6757bda2998f08be71fa92569d737b10d25b337e1941b9064698349e779975708ec4d3b20274c1492e773ae96d96901e97415fa202becf07587808994c7d2062277cd3110f97a1061578c01f0a9bbf0b39cb58e28b01d4dec9a5e524e84838c3b192eac077d4bd2c637bcf9e039bb295233408e4b890b9b7d7489aa7726a3de39d0d9b8e04a222d5dc8a2d3fc75dd25c2a2db1c6847b9ade6497917de5002f1520477dce31ad6622ad1cbe1c057eab0734dec571eef5501e0e56222e2326fd1b4fd254d8e5da4dc0f6678b7c2d40f9b8b89313c5482876a9289e0722bd50cdf13d77f1b770dd21f4a5494395de1817a56b31dba3106e587646df286c10d064eabee52d2603766536616ea7c802f92bf2f11a6f198464878b3e3a52a1a623045572657232291b58a677169392ccb8b7cc37ce93810750877e385a2dcab0454af1173c230d50b9ed32482c78209d9a5024f048dd611de6924e8614e95b0079532c796bb447d64587313e0ae43b4069cbd42f64215582929baa503dc847b3362b4c367e1c11c123c9c316d39c9f954f4448c8fc1edbfe49e0374fdf60763687170c47b10ceb88773ee5bb0a3bf2d58df9bcc3a5747fd838a46e0977e1fcff0514f7f7aaf8bf9a592ef27f49d0af64767795c5f3d7e81f2f6492bb951fa8012290148abd18cfd7c0abd36440595e8e2de8e6f6123da13d10cb794f26c9852cabce77e58d573e3b5fc001f58353765afb128d6025647a394657ebb879136647e012fcd30b21a9b253562506b7dcee59c03467241cf906b39224ccc7de81f0e6e3d0628ad92369746ea0e359d60e3621cc499ff955aa2e424d14ddc7c966 0 0 0)
def q93 : List Nat := eval% seedRows 256 0 v93 []
def v94 := (bytes 1208 0x1fb708b2b8e488257fc2371fc363d45e14b0cbdc3191c6368034f96b07a0323aabef8d40c6de38cc97f1d367a9c75eeff550bd3ce85924988f98e3f1f20713d90541a9160b94a17964872e795e74500a5310d899d6a7bb8c2a1dae745ba2ad381cae2c0e20f109a343ce58657e65546b79eda519c1e5881a6eb87bf024febe0751dc3c8ddde1fed2224dc64c181b0227af4de1e6a87f9a39f1dcb5263d2e161965f616b89dd90e0f8d704a629e5332d6a82077ca3a55a588c2cc33c8d77e854f788f4df244d6baa7718298ebeec88c7d1a334658e90daa7c1d7c9f917972560a042a037547ea65167e7f6a7607526503efb997ce14ea4c29aeb646f5e609dbb21179a3a9e817237d69df03241ff5581d96eae01eee4de722ce271ac76764785aa9b3c8c7e173549da9d66a38ff558d636acb80eb7f70d800320856ff0026405c4b22c378a0010275301c0a7154c80ff00c7b284dbcd7b2ba1a36862dd26f6cdb0956da53ec3427dca85b7a6bc8d009de2f919b59ad7c8071ae94cb45138c2537d6ac46a0dd823da00e8d0e72d32620e8a106004c939ac8b17c5dc7b3bea1cd2b595417826eed99904b9bfa9eddf7cdd51959a6e33114d36d89437e16050cda744289d7d955ae9195c1926fe3c3bdf988b72ceb9699c7814b5322b3e09fd32fb51349a0177f4aa6391d4174851c82737af9704e464487150efd3c883aec69a60625a13b2791e1669d096e89cbdfe3a9ff2323876ea2ab55192ac7f13af5adc922f88de342b0b7a5096a6196ce621227e74d8b18b8a361b144f6e0f671eeaef16570f1dc068abff1a0b8bb8932674295e6d00ed0455dcd205ccb9ef4a3b72712ad7df254d446f18f2a57dff1e1fe88a97894e17e77639378138fe75df07ff99c545e9b4cd570bf4ee0e75a0d0ceb4fa09b41879fd778f6255d701c418891df1391a479342d6c96c19d08a0fc4ae5b75c8142baaf44ed3c4a5f137611b117ede05222517f5fbcb92441136ca2d60e9f33eec6aa685b2fcb31ba8307db98ff468bdaa48526c74ddf48a1afe34b6925da9ec3d2e82d49fd5304913d93ffe84aec37f150a60291e5a62e95800b0add49967f4592c887297ebc23117d2341976bb3cfedfcb8ed386b5440e6462539e29bb67ddf4dc037ad4868b5bf085b85526cfff80e7a5d78ec9028ee5ec465898d094b2121b2e1745dae24b6a0f618e3e58507cfb029cb7e3c642fea8e84210cad8c148c3dac1dc5679976ba0145917b4b0e9b2132e3a5b531ae946307eb63f5d32091a1f7d8965029bb26c4438792a63c6601880aada6d22973c1c57cc4fc38bac8d2457a48425a33c17637fea3f0d401c788f554c23d1547b5d674854978e86ccef83a7ffc5e3ece47da23b8126c2f39f7b5c71e493f481abf374dbcb4a8396e4e2c98d3ae1f067a7fb57ce43d80ab3432951f34c977611b04bca223fc98bd8ca4be78f27f4fab04dccbaea384b5dbc69c6888243c620fbc887ee20504e19ca2071f0b46cce4532ee8937a79b8660eacfded988d2b8bc5228465100984fe118d953c6ed5e822d6cee30883ff1fce58caf75 0 0 0)
def q94 : List Nat := eval% seedRows 256 0 v94 []
def v95 := (bytes 1231 0x1415255666e2f414fab8946430446e94ff5b337a6f613ec383572bed4f9e30bb066bfe9bc550b78033ea8c8f19e3abd8f4077111557aea8712c8776444633215c6cda310d7099be675f4d4b9a592378e28b80ad1d4516046e24aaf3eb3259dae62303522c9b1bbf4931bea08178003e9be555033c52b102eea737c129aef37f44f24acd7bf48328f74f61fbb36fa0adacc0bab1cedc063677c1213688c36943f308b169e2517627f6b6f86806adc06561642f209ba45965ebca29b2acce9afac05decff0b9e71f621089cbad4a4f6baae44151ffea27f875a002b2a7126b23cb11ac8d69da988fd660b1fcd75602cc77495973c447cdff6f82602fc6321f63dfab0de036e47b7948be2ce3e6a21cd59a3a36fddde4c5fb463bcd95ad7912730f5c717f0eb1b87c30de67505b168a3122083a724208468125ff546e6880366c5527ce7f29c1b05940bb2e6e8a2e07315d3e870b9c3a2531fa6310874da2ac550103c9fea7583512a8057b267c810fae1b651c0ca7b727beb8962d27d2d763fe5b5dc7880f5fa675186f6e53825538b9730925a16bddee967f6a653340a5c5ce470568460e84ed44ad421ecd6206777ccc5230ac83a3cc69ec949aeff25a95d9e628e83c23bb5fc69aa67c8dfbcd6dbc22862de3f9979501443d7801c284ae33b4d23ce861d7b5c5dc793424e4f2ffac43acdbf77216c7f235c86035fc668c27045af8cc672bf5663682e6f1d9f86e81c39f290679a2cbc278a00b52cc0a7a51933439dc3280191b7d885012169e1c8f841e162e92b5fab0cca11062d25f8240febd11cd0b521adf874c7f42a6ddc158d3ee4988b34d3b6f86763ee65fe2fdcf5bb713b8df33024ec3dd8f93f20c789ef43e21646b2f218e46984b0135c7abda6683a2057798327486156ca6a0dec2aa08dac8702995ee7a12a04c5329c9586bf88784bc0688d6524a5c613c106d998a4fee9deb725bc9959887a44c929f46550d65fdd90d4414176d5c1b9fbe2293771356de80c4b8ca9ae983cd86cab79c4f3013a62c29b36accdd07b224a2080f09e5a541f35dff08537a446c4f133010614ae80a6376f2e4aa988e8f249ecd1ca59ab4938eea52cc45da8ab70600cf52c17b0f03fed4459dc9a008889112aaed734504fe83ae21f4f019a8d954163bc2456fc9e744c440d35ac015108da3de1219887d9afcb93714ee72b4de5cbdc22ed1d9a3bab3b0fc2cb71a582021a9d64daad72d3f0dd251f9bdb5bae47feac77c15444d5ecc2a75adecd405398cf2e5d1e5d918ed6865dec4f65f6bf522f82961c174b9aadea18462a739fba9a72819dbfc9322293ae2b9bd376dd58e36ec41d7dd1d9d73d346d77380c729c8912ae2790f2b8185872f60f2beca1fd7f18e5300f00760edae5f0288e351ee9a689659eced886cdd359ce2e699e51e93b914649ba19d5012bfc6594657d9f7fe89c343af047c0e4b0d438df415b389752ac4305c58268446de0ff38bf758a65f06b407e48f3b03cde493bd45857ad4eb1b0ec4b2011c6cf62ff4e052f0ed94675563ee6750c5a61e8a8cacf9809ca3dae58d89d940a0e28da8feb78ce8e89d59de4b2a 0 0 0)
def q95 : List Nat := eval% seedRows 256 0 v95 []
def v96 := (bytes 1211 0x16f8239ccb041d1f4bf5746a419089eb63ef14f11af890ea6ab7865821d569130279a46e4a4021f28f24a1456376259397f5552655d7cd74a5845c5e82a9b0698999dcb52da0c65841cfc5f59e0fba988d6297e4eaaf3d46c3fa909f7edec54e694c4c7d1e3d883b0a0f602fd82ac74fa3c59f43009865c1303b5d30bcc01fdf8a3434f9bf3c80fb84cc31bc30372e438ec62ccec4506ef5066bb6d6b28824d4b605ddd89ccbaa24e512d0db6a2f51e65ca1cb5cc8673878c4f6a5a7826e37dc13c08e61e3268ce930e6ac0a066f6040e15e16c0f7009934022e3345b5d36abda453b78714189d8505819aadb44fe2a7da0e17096d6d6fae49e8a4d6bf19accf1f89339dcbf5bf68446d19be768da465829e1247f1efadd1be3bad478fb8cc66e1dfe8ae95a26c5e5a074652897ab75ef84862ee94895c67a5c9d474e622a561b6e1db07044cc3dbaea131c74bf4867c7b45110049dd7c18d7cc39eab9d0db6826e8d72593a0d94f30c53cf346a80c9c6402c25b88ec876ed0774a153f6b34a06315f9e7f4b9bcfb5f7c1b6599aaa829790810112c75aa5c6b1424b8608894cc045dae0860d69ca9f2ad4f80472942765946b7f7686fa5424d5f3f14af8f5c321d95038a3125a1487253d0266aa51723e8470b3850c65d45999a48223a9e5846c2f421718385f4af550a20bf6c2c70012f93eb07778681d0b13dacb6f81d8575c85056f97dc9745016ceb7f19e3ab7be17c6a809b2eeaa033d33c534e7c8bf626eca954f5efb436a96c2edc2bae37141c61f6ec86befba84263dd092093f0c85b21032ab341fec0f4f84f0a3e1ba9a5658ef52ba40a29d227352deaa516e92e3b5663463b4cf204d53bede4b48e3d845d69b98534491b939a7180c30908c2c45175b42b5bfe834880854bef041e26e0d9ed1a924d33aad325c17a870ff4fe66bf40968e2089571ac9c0f7fb6d253e9991a49b110f3c9698cac09326409a1930e25f23a8b73d2f1641d077f5c9b14737d1b782f49cc1b2feb1f5e0537a086beee391f98c6b0bb0e54f4ae0c0ec99f2a864bea58324f0577826f4269f796de5634c0273b44926936709aaf52499a26349c09128e9e32c9956a68ce803547050da642d0b88b9b71f396fb5d5858d4af08c13b4e926d8b8dfd1bf6a6f66f982256fba10c6b67c0173d3b26cb50b2faf826833dcfe57a97ee1de11973095a05ff035c721f6b01a89162258e372c4029aee76a47d10b631e3e8fe77cb1b9a104c6907fd6414683b330469b99a2ce7be65383870fa06d943d32f262a67f0b8009970aebb532546393a0fcb991fdf3981d1395af36d68910616823aa3d588436a06f0353fd225e3d8f786490c7ae1a8f2e50d13935da4aa6977a4ebe8538706862427e0a2ffbfdc7b5fb225e1983b103bad9e5c77b432381ce8908e460e0551a23c85ee866449a11b1b0b0779c28e254d2dad6e39724d3802f8754f4ff9c997f019cb3cd8d495ad61176a319f935b3a4f036664d2f7c233b2a5e32807ee68a4ea970eea939f0b656f3c9037de0b92261db8ba462ff8f705ab381f8 0 0 0)
def q96 : List Nat := eval% seedRows 256 0 v96 []
def v97 := (bytes 1236 0x4d285e08d37885db0c5d7d6148c6f66f67e8349c362da45e0bc69c2f7ebe4fa0b8d2a75fbcf364321d8f60896bd52440d424bd118f8ceef5d0bb15933fb7011ee1ce31c1393913b20d2e85d32edacb1f95eabcd7586dd06cee65301231bbbf7d2451a15f0f7f466584291233e21df200ca6d158b2a2c34c5690d3e2637db2a291e200a12aee5b2c2d808322813625cb30dc042b0132a7279e09ef918fc47271b63142db894848267d7ee1c439a9d4ba8a27e8d614949c9dd9544f7f7aeca88d825444c5e6d4e6b9d573686bf7f8d5e3e8523d92399288401d0dac421d1ed2ccea103d5737d8997a583fb2eb541d36d5ce21251d910a834ccf74f289bcfb48dc409a0dcdf354af76b6b7ae4a35b2e995b646978a0e99686151838002378829d68cfd50c82e682750b1952e490e5d21175215755728be3d529043794ab535fda18cf7446bb2d660bcef048c9ff6fa41938499ab6d6453f2a6a93301da8b67d0657f94dc9d03d20f74a8b50e6769b645d773e6e034f9aba8db4d003798c9c1fd896c8e0a37362035d8ec7e6e10c55582d9a9f5237c4c412ca459a720b660b654b1dd267f5cd6f8b13e5eeb35a3283f838f8f1f5b6584bdb70d9c2e24511161d01cfde4241a60a3e442ca1c2afa8e95ed42554ce28b09d4168ba7ffd0b66ef5274701363678e3067b3e22b339ecbb98ea97469c57bd284339af1677ea7711894211b4823caba9443bf32806e14500f6b29cf0e853161a506abdf61d5a2359509e82c586b4f0b33ae467c6533c84c809f981f1257d34e1bb199c179d2d452b04f9914b34e2ada023b14a3a515f4ee855924e6ed730b2a551552268e1392c05368ef658b1efeb23624e78413448334f949542a4dccc67a5acdaaa2726d8b0d827551703d996115608aee9a6b3c9326ef222a75abed3b881e943441b227b6562745369d8b3ba76c0b0ae20dcd3c39fb7dc330bd6eb7cef421647c832f163a6bc9f0fc6df5ceb335de018c65ccd63a0091220b9cc0150503dece42317ee5394d40daad8c491fb1b910909451928b89ead07138e1fb7e7b44e045183ac00bbcc148f2efc93b42a2c9cb3c6cdd8935f419d3ce64fcd5c1ce848aee1d34cabd6eb53b5913d87bd04bddd39a6b94dc5d1e88ed242a4768127bfbec2b1838fff16039e4cd1389b6599965b4631918924f4287f91c1db1ac868ca019c727aeff8fad5cfa836a954c81342e9d2da98a08255bdeb4163a227428cf3bcea44573e255392bc55030ac51bf93a6b5e9e22f0aa509dd352640c80b3d145193733255be308597743697222aa879c3bbb80cb374d2dc03839d7af4788d315768e7e3bd60661a0b24cbbaa419bbc967f7f2a953dfb64ee94d280c377b8c12ac9bf287ed7e8bc04005d952bcaab1691e34afaa712d980adc61139764d5ea7bbcbf14a7469efc0156f278c741944fa05578d52f0cbaf3a4f321d58f92324f77cb1b2408980df1f3b75b84487ae1e3563f58312b9862b591a0c34b0e85b4cffb360f3e9effab15f4a0893d8ee6a5c25cd3d9e3c9ffeae68156f18a54f5c0d6e60661509ade766d7a182bef2ca19cfe3204c10622abb98c5395e 0 0 0)
def q97 : List Nat := eval% seedRows 256 0 v97 []
def v98 := (bytes 1274 0x145375752e0e4d1c3024053b4ed3d4fe8a211b1886249d5ff6ecbdf92a7a10920301bb58736a0de8ac9d92f3522a1617484c774f5a3df87ac1c186db6cc1ce708b9b2324c17f9526dedfbf80c33890b880c74606e74557937090368a5b957c493aa7732364644c0e3f16c31a2d9cf2a2a0178c7f8c2e31fc69feae7b345870f8d08071e4defba2c25d3231bc3c55f756548d7cacaab08fa4aacb126cc9f970ac4512f77c60ec2f1a793495f1dfd52608072f096de66c15428f2dbb98bd336e43cafd4efa3ee659e059b081c8cbb726ccd34f6be2415c407a9f4f1682d071cdedc870d236cbc6794ce96ed1105af6dee54e7cacc3e6c8eeb95caeb5b35e9f35332f275585153f0315831178eada977cbee33df43bba7046ff6a5ea7620a33d7011771370f66138cccad1cd396d543424f9a5c024a2845eb2cc723061e32a9b387b2b0363f8c6416cddb095e0659dc785972738e9a2e732ced41ffcd2300575d1f536a9c7e5e6ad16175b9c699ff2c0041cd8de308a14a0376994f10bdb1105dbbf6c9b89e16d360cb9c07963b91fc9c03558e1cb2f1881315d42dede2956fec8f1bd11b00aa4e71b5986c6cefb5fa61162dd8036809b05b612a69a8a7c1d477d39b6c27a2ef39ab2c89190c611af022be4d46247b7d4fd8135bc748c2e3dcf45ec674fddceec06d92e290827262ed7128374cb9d11f8c1d474620497ffec14dc25730a15e18b7b0d60b54b7c558648cc61c7c87fd0a789bec30d7f7e21a9c1011766fdbf64488cab948bac6a0e9ebb722f8adecf7d6b6350fc5fa7960140927dfc642ab62e038cabc4e5c28043abc7cfddab38da46733b30bb2021b97f1a17eeb1a1a5cc62660540aff40b79188a5b6347af07860ac34634e36f6baa5ff7fdfba46d9f99d37b92f40e6fd6831cba834f9120b8f3f175d6ad59c93d8ca5bca86b6f136c7b6d3e177942150b8ea6b812013b3d2651d9701524145a54b836da8e52a831dd992178a697eab91504845eb7ab39d61a5fc27740467b3e1698dc638473d28d371e46f6e8ce556398cba61c776aa55dd7076184225d0ab15c515933ce2f77c0f2a799ae8b479007c7bcea0b031a0322de1e0569adb2e7a332ec68e2f47f8ebc3b5e3771ad8fdd23888c82395d3ac1632d31a79fb8bde653f4c129e4397a85af1349575075b1214468eefa2b5df6e108a0fe2b5c2223439062f4b2bb7c7365d4ab235ff2d68dde2b2edcf85ad72ab987b71214ce0b94ce092fc522819570dc5761d446b40817b28de282be4ecfbfe4ca9efc4c887e7f3bbe70ab948fca62faae625e8b9dd6b55f5983bce038c40c3cc24d2ccbf51638e76deafb21aa9cc528aa993ee0428a34bef68a09442313e6f840079c7b1f7b2902940bd19eb1208fa459aa34faec8a1fa3d1fbe01c2d2f8ca015d8fd4b84ec4a4c7da3cb0a12caf03b653a0c8b26f0b0d308713cec501add4098626878dd5b026a364257d585ec6099b0e266c5f284d0401e952c287eaa1ea36568e262f312e0001b2ddd4b3ac95cd15407cca9d0d1c128542c8bf2215b66dfa4fba6281602e0188232146d3d5fe1ac40e3cdd26671ef654d1210d34f9bad8d4a6f6bdf03076536ffb5d1dfcc50c53d53621fbcc44fd01203ffe4e525bb006b49a392a66a0d789d94f 0 0 0)
def q98 : List Nat := eval% seedRows 256 0 v98 []
def v99 := (bytes 1266 0x49417e06647bd8a7a88144857f663671fa9ba83b8a79016a1ddad66797a0ef666b9dc1d05d991360b6323cdd4bde955042f036bb4298491a3cfae1c291f8705bf05486b2883e1633083d22c0b20d94616e5836c90f0b6bf5616c4f59db0f3116b397f38ecb7cc7319fdc6b90dd607b8c2eccb41870e780a41144172ceec9759e69ae84fb424237c29e8458bd8c85e64aa736faedf0393d6432f46e975644e869f8e09bad0cec56bb549b53397b82f48cfd8830636747e09563a3baf0e1cb456beab3e45da0b96e2ec22a0a2b9c49421a647da07b9486fa0d619ad15055ecf84fe5d5286ca36ece3a72d040a8af1de35a187a749c2ccea84bd5ce7d2a7b18dcf8f43c4df3a560fe96de8e7dd6789158f5cc0074b6e58b1bc3047f52233414f41af43ca5d3037ca2adc623ab0a24f212fa1849b14dc97c17a32287a94e5776d7214788369124bfcbedfcc3ee853346141fd132787aeac885e2755d868100b55f14a725629cfb4286841446d13d6655230fba4a20702ed1387c35d00727e1a72c29f8f4b71c639c40f61a68a87d1ac63d045963a1bcbdff7382b46481889a8c0ee0285b2455c8dfcdae270af14a81c469f0739cac285492a2ebc081f9fed2df3f4d12b0827dfa5406194a90de5cc252007804ff7bf968286bcc2850a6fbde02ed2a6792e7b79b4b9b43e5d43e2f39b3df19b5a3962b0b7e4a37e988b3c82f8ed4b93ce061e04720a991c4ae123b2d8a022263f0745b97d41c5ad0f4e08afa66971503b0dacd8b2de4c993cbb69a65789dc39efd2888f9c68f98da3239499da31fe6405c7306e7c00b7b7a6f7b1b60e5389bd07b142d328fd1a8d1a2eca57e039295376843a5f1bbd5268ed8612afed4ba55547852d5780b25074e20a812eebf82da6fc388256a200533d22bb250a01f65b774e1b6b574f9af7c0df4d60898ef12fb05aacf34575df76e6d84822fb06399da8b40c359fc22095c393acf1ec59152067825c84a64d4d29d6ec6682c08944218787dbaa5b6dd285b689e0bc9899cb50bac48fcfd8298cb69158779993196e948b724799d723969a62484e33d3021d760e638ce93afb1b8a7628779afa25ca9d94cb36466ff18dff5b3a4c88f1aed95d072a71429997133bce319324c4511f582480033e8e4536a23fc4e69a4d03f35c306b654f76509d2ad1f0dbeae36425f59da883a569eab4a28f2574031b0c6fe5f86fc72f594946d2b531df9990873826684f950773cb8f81f8e4948c10b7a76483ef51b33c3c98491d4a170aa2d7d2670a477cee45fbb41cf124e59a73beb7fd5aa70cb296afe15150caba5a9ed65029191c1867f0bf6d4e1b6bf52406db53d19423bab4ceaf1381b2637968f20cfde8364479972b3ddb919c9810ecafe460fa519cdc5f9b1fe2ef09f9045f184ad8c706046b670bcf1d0f18e007179c9e8fb9bfb956e671e9608deb5dce58fd3892f713155996e2c35ae2c59f7214d4e2552d1cfdedf553a35ec5ea20ca2b1d8cde6dee4cc9dc8d6ca8bc6049949707a06eba3a42fa74d07808ae15236b07ecf64201e926bdc1855923ebebef81f2f769d73456796d3c401ff562a0d1d962331f5a83c4e3ee03c316a7269201bcc67d181ff803421150ff9714625d99cfa7a6eef663a79c4 0 0 0)
def q99 : List Nat := eval% seedRows 256 0 v99 []
def v100 := (bytes 1256 0x122e654ab17b8ed8da544a1c1df83059f9e3a452d9a585b4cb37e54dc1b2f1e9ffa6737304c1ce98aa9b0b82be6ae89848d4cce39bd46d9cc3b6de94153bea1b0e2b700c2c9d0972461472630b2826998f3e6b24861c220e4cd4827b7d4b081517f3fbd9d3ad22e3bf0b0a91a4bc466d9276f0f8b77f2296db3cf6cf259e7dfb68c1bde5e203464a89a18582aa200f2f9ced6f85963d7a7b8ab56bf6286dfee50130f821297801d4ab3cd2d3666057bcb4d7306d8430ba5d69d5553419927c68d6b1259fe94208a19c9bd244ced7f4c7f8bd2cc91e78aee29891dab840d9e7f9ea19be8141199375d37f9e6bf9f98deec04ff3fd761ce0a8d73fc9675a767cc5957effd22c23e51f08908aa33e96d71ad25223dc61cb936ae5da845d437651dd87720660f7d31aa8528559faa71af8d4cbe2472fc7f47fdb50d749a41ae4283d91f5cc41cbb0ad723306b69867f79f1b02a20e6cb339bc9c581286d9f2dbdd59f994939b91e71481d277fc9b0b8ec58a13fb35d67c995695c6723a42066bc98a5759780026edc6d43a29e9301a7bb41cf28af49f7ba95441a3a61a76efeb2a3f83f3f398c7a06aabef5a696924501cdc7e73c05c4c9c197e10cb8d7283c4a8ff77197703c56d838df3182d80c7efc1c327a77e8907fb8dda78a50019077892c28fb1b43a2c51733ba92877ff904f42d0bd02ada5d6a2ee42c04369acfb5ce22938e42cdd87a27c792c89594c30a002efbddadc7efd477086d2b9625f2b08987bddf6e2566015d87983d533b7d30e62959dbc8eaaa33e12ea93e66e1b4c242d35b424ba164c026c7861aa5a648cdd0f8150fe23276a39d200b4292f0caa6648b9d511210c26f52b9cbad373d362ecffc847925d5e96ba054d404527323f29c3a1d5b799f7afcf18a1356692192aec661a1659e97d2961584ef4d938675f18c65eada627567e3a485ea14d9b7629326faa597498f022ae57099390759db82f169ab5151eb6f4fe1fbb3ca340774ea0eab1b637bc8d97b9db476cfcec4232b09a008a34131afd49095a623d6eaa19b8cbfe529467e6adaca7a5f85c39e0421e43171d0139972151b349f30ae8785eb36c088fe4ccf1d46abaead97f6b3daa829055dd2467879f48bcd241f527f4c4ea5b79088f45ace010e84ac753da855a6ed24a125b7332e57b09b80ad263b380105511694836df3aa44ec1d1c1db865d4703ffc571c0808d12def04b15ec67d1577a4400235e5de90cd3e7a5f4d0d951bdab2b68cf84b96d83d11123b89adebf81a3c7d78c7bf8bbd15cbe51d82b99e9cce516a08e2ecec92d01f323a179450d53a5f03dde603135e155a4f89232a725895dcaf71aaaa72d08f01b63e62c26e49fbef041f13ef83ddf47ddd328d0e6dd6a63c21aecdf7adc57f0b882660c7af5a3f8fb4547af84c86b226a07ce7b3c0546d394758ff8c9643652ed97c071f50e9ca68578413dc4158e37f7f645f6c3e4d49c3287ccc29b90c8f3f249a3a14c16cbd3be248f4f9e4bb7bf4c1696682c61574662bcf969ed88a912307820d0762e804918852e95f807d9877cc334274a879651f6e09aac699ec800eec23ca06e034c1cf1c56adacc9c9506535cb82081025d3f61fe977202 0 0 0)
def q100 : List Nat := eval% seedRows 256 0 v100 []
def v101 := (bytes 1274 0x1f4e67333b8dda145ce45ecdf9be18e1a5757b35b594819d0c4d7bdc1a6cc8e1d53abd6df06803ed0015c419e242e589077f251d5ffbbe6d9a08cbb30a1373ee8cace22213ee7ad3137ee42c183eba1e37284d7f6a77fe78cad075f007b191f38cbe035c43b0ccce373ff3623781369266f7e7b67812fc6eb7d6c1ed176fb379fe50cbf3a30ebdcfd95b6b2a876c42a35a6d3bd481af48215d4a312f490208acf8a833bde57811eb3f24698cfb077d196b29341f8708ee52208eee72511aad474ca6910f5fb127e93c506f63b0dc56fdbef35e97b4afe724ebfadd274f8274b00be35803ea497e3bac8dd1dba89505752dc6fa1d0d48f70ccd4a3589bf256e402ea5be5c4257fd8b2211ee4625245e0dd60f920ecca004262f4729b3624f898e23f720ffcf1f4cde1082e7de6997fce23a8497631d5a9afa4d74a504e936337dcc774c35742cc7190697b1d9101ab1a79b0b45ba3a8290160185351647deb81015c8c805b35eab172a4a979e492d3658fc02ee308b4506a043f25b1bfc476e764c9fa49158601f2240521d8f77fda0d2f0b6f36f49d3c735da1ed8ca4c68287adcad8f29e7122eb504a64b61b4208bf3b66ad308bdb78518fd5e7aedfad7079bca1402fdd6986f358af5f1873852c89a85a09e388a0963d45bca451b7c4f7bbb0d02a50b7d111bc560ba51e00b86ea7e0352df5c94dad6f8ce05edc3fd69e9db64ce5532a09212a0d4813a2329f4d156b86c7a327c95112abad3c54ad8de4b28696a02ed715ffb34e20856e946cded048c73b1147aa8da0e49a7061772c9bfc555abc3c28969da503a71991f7f73f82cb0c8ae8ffea24395eb452e2534e6e540cdeb4fb1592ba7ba5abe0c8abd39d8584384c23753ae6bf4482d4a54e53f692fa923d5ec76d3e5e58dd0200bed281159a1332d61c30af4af851c20aa0cd0aae245f3c26c615894b5dfa746e16fa73c73cd909d1411e673673095f2c7347423633c78d632cae88f1be72374ff1fc5877271e37651d3d66c421e462ef5ad60ce019593102f82d9335c0aa00e908ac5c227799824dd9f872cb5e54136d8f98162e7dd57e4a8523fe632947fbd55bc9cb7ae599c21bb17f55ea2fa448891776c126460f1bc281e5804949c80e344bd576b389b32151686a82f8d4e816b4fbf6244cdcd54265cb0c878f4a14c2fcaa7b8a72d14c5c8674b72d81dd73519844cacf11834d14b5091e3a4a3b352bfea8fab54071ccb39da59656e75a07b406be563db89bacdcd6942c2f7ca1a4f3344dd6bee169cb38762a8821d9993d1cd865bb3c58b7a1000b0811a442fda21576b5aa8fac6ffc2ce391d722b647335829b98d3fc8e72a62ef72881158ecd377ca66763a0d3e89e12ffff8750909d0a4ea7c8c0fd2fe96a7e82f865c79bf0c35efebc1724845ff6712bd76f1b0a72d573cc8838013635a8be689227f7ee85de31f3a760e14b5077a889a466c2a3447815119eddcca7fd977e2acdb2ee8ee7ee282763fcd0525c6b02e197ef47509b755b7d7a9eb5177b5bae18d24cd225e9daed6b194250dacc8acb1f27221a2f9cfdccec88bd3c5932178bbbe92b9c5bcdae088e70eb9c4501e29bb1ee0d4484373ecac34bd80ac895cabe2beca68bb255434935ad21a1c30964bfbc2a8af214 0 0 0)
def q101 : List Nat := eval% seedRows 256 0 v101 []
def v102 := (bytes 1281 0x23dac0a163244fce4968a023f9ceb3dd064fd7ee93d44c3bb99487b1509152472209344b03ca7bef25b940fd56cd8a7d5eb17718ff9fb293607b2f9d7c421758e6a7faf0b9d9f1711725211cf14b710df49472b2eeb810e038f8c45bc9a48df89e798300d7396e76407b6313934104c845198062e8461ecc573b8ce9d578ec7aa4929615cfc6bef0da48dba970190e9a586dea8076b579cd4809ddc216acef49101acdace3164c1e70e7acac1e02cf295c10da84e2fcd0b97215dc1fb661bca219b9d653655920f3e2c61890568e5922e1ddcfdf09d5b56b2261238bc8ede8a823ff80aaa25917225cc69dcb08124e985a355f75415a94e83b2f49df6dc2d829afcfd329d074b3bcac6d0b6627bee6aaecba01d4abf47a0782cbf2ce1ee5110af4e9b7b07d986f6663f0ea619638b5a53a672a855c27048fa674a4c7e0b4ae7d0c5aa13ec8d7ac21b2f1112e3aad1d25956b99a35f5c879d706c1fee2c87bc0f0e0b41690b76a877bac762c6ef6dfae5f56f4c9c8e53cd586b2031dfb99f26f7a831f516775c96af734a062b451b4dcdecaf54c4097057d627e3ed6499d8d6899bb73a31943c1f2db162a20608fec56701f32552f4a6d5a64015a054916fbace914edcc2acf56e23dd1ca5af97d0f8cbd4cc7d98bdddfa83c5dc3d8af5a0646b43a2c470795f2ad860361b01b4aa7bee2688e92e510cd3f06581513c188d392b787368cfa655eefe00f24fecbab99e093a6ddae25e06f524e2fa2027f692a5437bf669f246e7239a46e91315dc4e5fb7ea17051db69ec5a929d7d121baa86391610772be3d376fec329e47fae0b054f5648d94a2ab668a22a64eaa9d1ee755701105f3fe3ff0f3e5a20478e290c4f099f9373bcf918406898c639275fb09802971bab7a5276cd0f070534ccfbdebd0a601946ea83b007c9d03e0713b1e3473152d99a614c0ddf1546e3e8500d6b4527fbeb99fb517e74c39fbbd7aa09397453e156a3d0b92f7e1a8396ce23e770b288024337b3f7ca202671ac1a90b32dd9b869840eb12cc8d63f590946a171f376de32098820b8bea5935da7790097dbc40e011ed0da1917ef1b1a771caf1d6ebd490b2067693f8a7e4ad478f9d8c67b012edd26310d01155d658729cc15981329de469d807c86ba0a7c829b5115fbb768093f72efd4019a004561329cbb157bc0087889c75623f508f48b7c3291a674c76dbb39e699506e3a9d326bd9cb204811763c648b4b11fb230037df056870ab0f77512ca45afeb9da8565c3cf5c90ff9d010e12809142275559a076571bbd7ab1ba71f1ba0fd5219950f1bc49c99b183fefc05dcf273da409e45ae58a72ad3d763311818cac720d94f8c7a23a2f9c0eda170d164a04aa8658aaa2032a1074a2f021369b156e11d736682845c713c8ae6875c87d8e01beb401338e14d51efe8907ba5b8c42f3f540f26db7d8130585377610740ca42f11c469b3c5c76718597fe13bcbf8a2ba030bc5b45267774bbdf835cacb609d14c99963698a97d5ba729114357284f5c8c4a978032f2718b38ddf6064fb8d3547dc501f33113fb47db588fe23da0595cf3d0086ad8582a03097f21aa2d18c0f42750e21847b2fac9eb53c90e7413693288e486114791532f78173c7f372f82f04f733db8428f4c6957 0 0 0)
def q102 : List Nat := eval% seedRows 256 0 v102 []
def v103 := (bytes 1248 0x31b4660657750b4683cf35f51291d06ff4947cacdfe52bbe1ae923df650f4e807adece9bc541cbc5e9606359d30ab485b32e0777f702445c789d6e922bf0df131fdcfb425ec492e23c112af21e1c2a3602475320e8ef1e49073de8b83bd195b04de0815c188286510445802ac3e8b55fb55aa00af69e4ead2adce9b80a7f07e4356b2374d109436891f0a5ac0af2f5c2a9ab1a1279c4430424b3d73a82d47de3744f023276f2ea0e0686f59fb0b4459e05c03e65f48b42e446be03b57b70bbb907f1ca3c9e1b7ed2231bc78c8824b35538766c431d6d13bca9131bb12872b321c2f116df722d0171a0636accdc366a03caebaf7acff81f863999b7529978fefae0d36103fa6744baacd20717b1451c4a7a7b7023ddaaffb05a2d15212c6c93021324c4e8e7635a7a99f74cbf3f9e4f57817897fe1829e98c65064bf460f37a0beaa7c3fafc8da3f77ddd28f0b972ce086394cd95aeb93c43aba2c49fcaf0efb642bac752f1e2f0e215a63a2d9befb29a7e829d9b51a59a92b96afb04da23d45b40702888201aff05841db45f5ca18d06e01da4237e44e711213e60cee1643fff5dc6e339257bcfd7c396700d7808b4e881e54d571c482c556419285e1760eea7d40d09731600c11ec5fc826ee61878715aa43e309c2c52d5afbadae6cb1a9cb71efc704b7c82532d0a916f9b793516dfd6c0ebb5a8a60810478d546bf394eaa822ce20773a99f806ccc2bf152343fb63e829c99d0761be5540f6e4dfec76c8f9c25826b02936016a4449b4045d03c7204c247f918cceccc02ad01e9eabc75f24e75b27d03464d8ab16bc25f0547107ac5062df40c014cae40cf9024dcfdc6a4fdddce276e0795d71bfcfae8e7b870b6b8624d705b7c854691bce01a76cd091be268affe5f8be35f925f5ad371efa225b82bbe9b7eb0a43a932e8126ffc41c38aba746aa6054abc5a0a6641b8ef49e9b009f901199303479b3d2673dca43b35ff55df43cc3faec853981af59823c04af9b68e4a1da388b09cda12f0cfc2db2a89ede9cf74c4c0b9a2ab4c7fcd8c84d58ea26e1fa98232485fa289b59dae36c19f59085830e3fdc50c71335f748bb038231c5792174f3cb6595ada6102cd59eb1d77f7149800b88587a5defbf42465e2ca9bb6d0a589f9e2ce46164aad8c24bc5c1f44ec3cc0765110e902843a26670731790f7f5f427239c0f1aa5e6cc1721ec373ca9f1078e3d21818a291c8e11ebea50029bfbcdd97032cce402ecc653a75466782be01c6b45393f69847c6322c2b44b401bc7abd594770bbbee4cda2624239997610463f2dffb03e109210c3cc204a2a93a3b35ba1935539a3395059546497b3c86ea21310a727386514c9f4428e56c4d76fecd55f78f6f4cabe11fda43b3d5b6a44804df80c0a8f8664a5ff6a3671cebf224379c0dd001c578882d997caa440b3b3867f343fe7a0966f5b0fc5eccf469a462dd6407035eb0dc54f49194b1ade6d382373e2c337392fa6d3abc64589a6406f53540d9c704cf341d302690659ce677ea685ec74795cf3c2331b33d731bf9f2e89a396b114ea5f23af6537915ac8989b0c29eba0aea360c77b3635adf3bc3f7d285df14992afcc64d427df9eb2e06a8bd6d5e9 0 0 0)
def q103 : List Nat := eval% seedRows 256 0 v103 []
def v104 := (bytes 1263 0x2501def4bd3392bd95046c20fdec5bfdf74ff05a8370b3f1c501217f63fd1c792fe0b5f7b69cf8fca3bf3bb4b3fb41cf7065dd334c7e7703b3d2798040a95a1623cd53fc7e4dcc2c1a6e5a47b2a43e036902f33f9c53859bf5879dc95ae93fab896c6db7bec63ff3c8e89c956531bad662683307ae46be25d202142f4d0a4fa72639959907b93b5e9721110f857fd9aa33a47664f0d9fb28b6216e14b244e94d4ba5123ee3e594a872507beb954e1a653693311f1530ede526cbfd9d388d9b0e4d3c9098b11a37de84ef62ced202f775118e4d1889d7a528b5a8ed70b6a701f2db0a96474aae499c41b936b92cb270d0befb501344901b9d2515b7d25bf39b4f78b92d32822bfbd4d651cc1198d9f1b503eba674b61dc7fad6b15a734193357d49f312465d24307aa39e353fefd8b508f294e836715be104d627ec37034b5747c99a3638f9398af1be8dd01fb0399cb72bc64a3c46790dc6459fe37d885c0851116920061d3d86c998fca18bd80dd1512f083ce3d09612210fa93289ac8d43a21926ed5fee14dd8141d22af1bdfa197119c34845c3ad1952293c3b2f4b31f59cb441b2a335c50e8ae718317a23a17d870d5416f8bb557b9d64a54706f25394dad493e7877634255da911ef98411a50d2d113f2468e9cd046f70631a67e73a302386b0e409fc93fbdfc98a2e9ea9f9b5c1da40a6ebfe688049c2a137bc5df78cf2d7c9808cb329b9c8bcc8ff4c871aaf10320ce247eea021421adce984ffac9484b78b38ce8e9defb39502927c8dc1efc012103de95163688826eec40de124343bc26439bc209f7fea11a8f8493bde4e0582315671218cfa3327fc195a5254d252d9c23fae706569577e39520ab2e147d9493df796d4b83792c9e25b7b276e9e8d0bc361912c75ae292fd19c2bb107c4a9a4f9aff1db1ad00fb72a07d4cefd7e544109b560941fb09d68c2bcbc0c5d53e113365c5250528a488ab85b02c8e002172d58255496fff993cd763883a0e3a4470d9143123f646a7c47d90d0063d6e8666aa09bfdc658c7cda59ac5579af4b4890ce92c9ec1195e140c6dff5a8be3c941854163c31aaa5c186ec74959bfb5b94b85bc14487ebb2622c9bb5a4311b3fbb7a52959ae2fad74d71870be242a749ca3a6b1f5c4fb6dd61c667e91d21bf917e59b515b794cda76309c15f1ed7abaebdc4ececc8d3cf111b69219008a93df1b94cf98c169506668a24bc30ed659ceedee8577eb3cbde64317d834984e290de9ba0d7f21c5d90eaeb1dcb49ad507be7753ecbd199c9216f13b9ec50b809adcce8972f83edc06fbbc5a5970142cd70353c31b6b4f1b2c809497d21e13335d6d3d6728554213910614cfd8011ebe027479959c9571890e1eca8f87da16e367deee84c92a9f39aaed26721409f1be67fa10f02cb58f2511ea6083e561de3d622ad7fc2a6f55abb482ea99e89d510a966e1cf75d8496ac2326b408bb82ce1794d6b73f2a3590e9d3ee10b7d8aa6a484a1fdf6064513ccfec531342c6c3f33611396ed5d03490a0a6eddbece094c8e690acadb74200b41ad66b73727acfb7bcae419d22a94dc2aeaf681bc323a73f01dceccf09ed5bd66f3aa0754fafaf46a389b80a97f72a9b0ffaeb3ac0a209ec943feb7e4fb 0 0 0)
def q104 : List Nat := eval% seedRows 256 0 v104 []
def v105 := (bytes 1255 0xe5b86e7e5cb2556e708959c57906cb6b29fc328c9ea0dd14b4b5e172ef5523efe0d807185e7c5b6e373222528e1bb3ffc026cda77d62ac9aaf1c4ea4ba28f868e87732b939fec1af33703cf6bc499df0c93e9393604d9bf626e599f8f9f471fa5a4037c06f0e5b440ea3eb0cc6426a96fc5546204880704c0af7608999124c13aec2d5d320cb37489370e6fa9613c4abb00f30fce5de11f13dc5410b037641dcd31ccdadc51602795775c1e5635f7dc3fcd6c51f16a6454ff71ae7c28f1d76aef463e383b7ff9e1f8a243298f357dc264fdfe32662809e0759d5cfdf18d29eb85a22d658780a94a3493035d2a38f75b1b8c7e41d74a67a24f54cd3144c2b0f3d45a58ab201538566437064990b22477616bf5832615573bd9481a334407e02e8014f92213683217dcaf003caa8480a94ede47f54e100d1af1bea87f220c4dacc48e20343fc30dd64b5754cde6c36ff35bc620d0a3188a028edbdd1ad08e35a38fe1657634256aa1cc55d49429a266db29c54e40bf7390a7270950e17c34a86b81cf31d7bd949d8472ece2fb2ccfc1118f22a6d1b9f203dddad18fdcdaa84190ff52024121fd3e759d60817537a884ff2095af11f04c45f8213969a312b9a5fd3dc30c199b731f9eec1bf26fc4f87979868d67418c31b3d26400c90ba36aa5038937797143fa95872bbdf3fc63d7b80305c17bc1eb5b19205e4df8ff14d621555f16451348eb55f1d2b9b039420138d942d08fdae4ac5613efba37feed6ca2593f5d003230c7cb034951a86e4d90ed2ee3e4f02ce80cceb101ba7be35ff4ffcccd03de98acbc7a4523b22dc12e5278c3770b4855f123ca981bbedd96daf7423b6db59056cc7873a6c9defba087b1514e1f788a08dc4cac17ea80ca7d5e423d72f65be305e74a882d4b38b42937470af768687c527eed53d64d451804d5c4568ff2b2ad18c21e629683d3e1f92957dc3c89148a2ad090ad315c50c2e0bee76865ce89b7158f8922ad15c5a9af4ebff5a91186762b8f6578477a4a47b165fc870dfc4dfbbcdcbc73db6c0ff9be10e6914fbe70aee65f3ea2d7eefd23f59b037b18a23adffdd705b3e89be8d757fef650d3def961cbb89141b8b6c62046b4f2c2360cbd5a59a06d2793cb20f2b939e3fc1d760c18069bdf9c60f7d6a577456ed7ec909094fff6bdbdd571e43e1d9172c2b291e9866f22efb5c7d414689413afdc83a0f2147d9e37a03a16fd175b7d36fe7a2517cdc2917299e169954b36482763322e088ea5e24bfe592988615a6bd2c64e6d956383fb8c03c51747a717ad3ef747136f21ad33e7bb893797f98f1420ff5066ade9e452da522790db1fb188f8ac3d610bdf1e3557a8903e9bff936127ec2f22e7f9307b5c059f874deb1fd782d8a932059bdf2d407851a6422b188ae0484a352982ede4f8599ba5c2d67be10d78b8080c5045161ac2e5ef270551c6ee362675c1f409df67d0ab90f027e0707f168e8109a3837b09db4338074f11c5e680fa8cae5bb59f643107a6d45771f6ed0e6e738fb551e814c1ba79e309764512a0f91e261dcef36e0ebfb109d0e95eea7ce564ddb08ccff95d7ae22069b2294ffd3ac3d324a198588a109ca65844e4449b1d7725578a6e5000a61a9bec7d73fb7d8fc27490a31e8 0 0 0)
def q105 : List Nat := eval% seedRows 256 0 v105 []
def v106 := (bytes 1288 0x154971a0217da3529c0f63da98c23782c9a75573e221d958665d50272e0a944f3c1b6b0afaf88677a0f210ecb86a9d96ee8a95c6ff5461ffad5c296beb72f359f0677cd03158b945910f6adb753f3ca04e5804914da0739035f02928689333942c4c162d2aaa6b4f868317793f6d8758ec496659569901842e92d07fc5e2d1409e5bffaf7d7e7cbe6a2d3745b569fa5612ca90053c031cddb20f112436e098919869a7376fa7cb4fe20fd7453bb6e797c6553afd6bcbf103ffef4f0a87da8944adab718c1f0583e5bfe4f83ac87afb6b49ff6cba7a9c27bb495dc162666eda47874e5eb647a531689011fca03870c68e6ce492c80f1c67b4e9cd029aef36843632a9cb17582bbf9f6a241a982f2df23cfc7430f045fa7e11d756d2bc25af22ff2b22a849e2b76ba122a88f32c942ad6eaff819b200a0600746ab7a6b8a6cd9c17123083dc3427c8abe6c2d149c927839a2d9dd462c89dac801914ec974dd275480cb67ee46dd2d70a9160f949082fc5546b428c16a0562557cd141429869d59266559e76fb17ba30c060b5d7c2dbc503a0af5dd82e47f53f24bd4eeb71daa15aabbb6b9ff78d117a3e1903675b26baed1242aa59a9d701cdd97bf57dd1bdd2e1627a4f3cd5dc32f39a5f971850a985b142a6ac1da0c610404d64961b2bf9c77a99820d667f526da66d34ad8e64676e4744e969ba4f4a9d9b5892be995d246747e8c77753406a4edc4f5bfea045233d24f93fb2d2d68c9a19cedeb342851110f67124d9f66004678719d5511e3589b4e74cb8c2a7e982f168c90a0344feca42e0cd445d5b21f4a222688032f27fd87caaba328b49c6df60c14db4bec7d889678c06bd54f29bc2c50329e6b99498a9f7d9c8c0d889eaee983aee5dc06cc2deedaceead38986ee71a32698a2cadd83181bcba73081e9c81c53a42386d1e93a6e5b4aa473b5b7412bd996d2f7f29d9eb6ef3ded1b9d42e1d048c2db215fd1f927edc6e7ad852ea462d69845c28b39303d5b5826b6d1ef538bd79f474bd8e895933a3f361246b0ded9897d32b11f9a7d5433076d1886def98239e5af11c2c07c24782c663e662739bb508592120f1e6b48d5d7575ccfabd9d325e132e4d12c52efbc335f16e5b6e16770329a9329504c3201cceb6da1028dd6b1167b2ccc9c1152da4d6e3fe8da5da632a13dde754b55c09f8d11366d9847c8a70b5ba45480c8c6bc0352122f6362ec59323d6189ba76403b85b88d73d131fadb8cd798f3969dbbe8d49216fbc5dc0c8c1fba708d44bec3ae58e7a0c4dc0b3310496a0770ded297e426e6df8f464d8cfda651ff8819160c96802f7545db991235de0afec8f6cacdb10469cb083afb2ac01eb389749784e471fc68f1d41530809ce9e9f244656d2aa445b7aa669418922449acffab3c055a3e4b23537aaa73c3f42e925392176a900cd08532beab02ea403965742d13347a7f1b22327601f0f41f5a36bfbc6249b03f2875f4a859ddd178ff537fb3987ecc88ef29396e1e562c058abde77c578e6f998a074ca5c900cbb8e1f3d219ec9a77092c493204f47211793b6863ed29d62f15d7948786bed9d55276d3526d12417ca0855667fb84097acff5627d3800f5131412bfcfcd24410eb62eb80f7cc84df05a575f03aa6092ac90547270eef15ffa802ecbf55b7c4188864844bb2afb2c3df9943f28088ed64842d5 0 0 0)
def q106 : List Nat := eval% seedRows 256 0 v106 []
def v107 := (bytes 1318 0x256c9f3b751001ef050a22f632990a3ea4b6f94908f0b4cc424e96d1f22a9eed9374e7fc6b2bcafc762ad02382d8112402c7f4476d1fadbccaa15d5fc1835e8482615dc28c83c8da90e4d1fcc60a113ffe7bc1d2230a508e04194aca515276e08327c3e57ed95bfb7d92f795a95f14efbe03f653633690a2f1e87b7331413253b0b7b20f810e262ebe3a23d0a682a88903c9f520ba8ae594c10006fbefe87f0727bb0e8bbe7465645857b8bd7bf4aa7a5334bf54ef475da567eb85bf955b4b18f010132d29ed40f29e4d4291265ab8d8144c6c25b3d9b96a8ecb8159fecb914f236a521f0f27ed516d4d961435764f09e2a65c11e48b49b200a300ef1c20a889a0547c1d753aff40a69629910f6ac0c94b9fdbb830de0e59639c5d90d602e3e53012eddd88a37dcd7a29218764a6ba32117db407247b17e2f9018209a7763da8fb2b49a2e1777955a78c0b81c6b2051c9ff4131b64115baa589a4871cdb06f2deab1e8c03a9384dfbb0d9faa86cae8140e17d2dfc5b83d6629aae0f1b28e3218ec8ef2d43ba005043a3050df445f35d3cdcd1ff46ffb778766a52d34cf12e7ca3cfb9e1d29aa0546d99935b72b62b5becc42e8cb41874088e7e803cff97b62a54b31555eb4c2f39dbfc6d321219d0f8e1f4054682ce21eea7bf59e852f6ede216125892f0a142c941b30cfab6d202efe0214a3c795e35a6898e4bc157b50bc36082cfbd6535aaffa9b2af3da12f12a0f5f28dc43c789af6154a60b62110edb69eb54a37bfae0a01ab669749cf7abf7bdff80b3fd64b17b7f7427bf85088238a11cc5f25838541ba2d50f01f3bc6661e4f22f055612d945ce74cab23c4d01a654d45d681a8903c1f996d109bc0f17b6bec73972fd121ec1e6d47137e6483cb97157d15fa7cb39971e7d16e57821bbea4a92d6ceb90d937b48074d643f0f1dc6c852a3206a66be71a0efbc8273a44fab0fa9767db2d37f4533983c5148816601717c180adcc59b3b7dee2a7f069f38bee85483051d1a7b460f80782eccf41827bf0addbf0e115bea3632d38086dafb126f3773751451f8185ca5d0cdfca42dfcbac93c7e0fbf6ac338b420b4170172ccaf0570104ab78153ef9655e1a6a54ff63d068f44b6ebe83651249ef5365e3e68b3aa01ac8df68ffa7f3b06b09b030f978cb18110d23235dc37ef0a01d80854ad5f852cdd5ec56eca664de8ce595f79f8e1aaa877045f34c347ab6245497654b63cc322a4658be5afb68bce52ea309ba35c8f4687448f59b489edb843267083331c3939ceb11b2e4888c5d7a7c34fc1c58c6dd5330e5351ef5fb090300c3bd98d328481bc3f3d563edee8baff8f3b0d988c0896a23cb6544e0ccabfe050030474d4a7722de7e8840715811604ba6c0dd7a6d15752c4e62c2bf1703150436924a195fcd8771b8632906bd23721e4cea87973c087cbbffb3513f4ff891cb44169d12c1934fdcf970cc841e5bded120ace90345cb3aaa1db2fe462883f89a4970a2118d15a492f1eb356533cc594c9d93d7848b17226426f9ab46ca0a0e6e62a3385f375ef061957e57844d5aafe52d395b8a80fc1092be87aa8aec7c24f4e1bb8e26ba29d7f24acae500091af23db27cc9dafb8146902323875a5ad563344655cd5c2b92bd0b37bb9c751643aedf39e99d5209ac152c1a7cdd8b4395fc77b27506a0044edd116bd023f8d73483117955e6ece7fa93286 0 0 0)
def q107 : List Nat := eval% seedRows 256 0 v107 []
def v108 := (bytes 1328 0x8d6fda8f71a05fb04f4c0c3244a7c61a202617eafede2374b0f802d4513ebbd4b6a9d01f94ebba946e6a6c2cda2505ee4a20389dd22d95a131ce49e2fab90a476e19865abc2490108f7aa2c098037599c92038e83f24e6d88100a101942adffd5c25b1a17c384b32b470940f84e4549edee0bbda1f82b31976b96f0a219533fbebdec55ed78ae22359abe35201656eb60c219a1b349bbc76d44f77b0a5fa1a213f053d51369131ee067ce3b5b0a9946e48f6cbd0ae46f682b991c04e8c3ec18751987c60889392a19218b4cc2319787beb6f10fa05e0000c47f10d56e76d11098627b282b8a6f4e6d21239ef8d6ae10b1b6388db0c9006c4105305111b08774bfd9922bfce44c426264a0ac41263a83203660d59b513c1902026eba7794b3d0bcfb6f1cc3bdf3d22d939e24f730d098c06aa1364de355a977f1e2dd1ec862122cd79ea28d3ab96a7de9e21ee89df6d26080994f2eb10b0de3c886e8dcb751092784fd8729f250ccb76ca04f072d6ccbd94447fd082720d473f0f35ee41940715fdc94eae6a118b574d7e676178db183e6e005d3b5e665b09a17abe817f63eed00089abbf488d2758b2abecb8e99813c5ccf1a6f7c66a89ad0fdba3d77320db4961e1d89ce7470628f01100d5bbd33cb31cd181f73f61da38bae7e16a07d473698f10b3b31923efb111594ed7c2be038f6d9b0aded99750e22d28762dbceba3d8375b92d08915540f573fa9a26c631875faa89401b6782615d7a197057d8e5a3e401848b043fb4fcfb09d45a1f215f315b89f27b77504656dac668cb74dd42eb774c44adcb90872ecb7fdeb08e6ebdd1c83e18fdc37150352dc9357290f529745cf118de4cf47d22c87f566249c76dd4434a8d72f1ed58c3c205be807e684961841721ae68e34dbc73daaeeeb588c590d8f8b23ce53527daf26f5557d079cd4a5eba04ad052a728bd13926b2f02eec6947bebed4891b0ef16de581d375efa2119d4c71eadd5372e7546841603fe9806f2e317cc72656f5a6416a6b65d770fdf25337a41b11c3bb6467673c2e6ad6192554b6c3e65331cccf1fd7f9d4a452f2de3d5501b98283533a519b8caf6e2567ca5f78f3f6bf4979ab0f8208bbc4bf52f95829142f6b425fecdf42581ae93d7e7592efb7da621bbc252bf11597c135b535b2bec332a3cbdcddcc72d9691ab7cf7c415a2669fddaa7f0aef3e80c089a57fdee1e51568ccdaff5517ef25513291d119c9a4016015930d9bbbef7197deffe76ae8de95aec7c6598ee1a27836a912eab2c78dce985ddf2b01de8f15995d7f5d1745080c1d67a6da0805ad02ee7a70870bf195fdaf463a869727e3ae360d5bfa578354bb0fec5d309899e0a6ee063d2334d06fcf931709a14e39de5deda25ffcc7c931c3bcc71b71ed48d6d494238125081336d05a4c4b6d3d130691f7646144475e5b34767911c6d2cc5965738a6d764f6adc8da1ed1021fb4e04d7eae5f19238dcff1f40f8cbae141b8fe1093ebc70fb3ce584df17fc9d9130b03d60f381a85d09b8f8394199a2ea2773d371817517ae1f8fe3f6b6acdf7c9627e7d68c4c721bf5252aea5e4590b0f0f7b0f6e9cc1fd771451f6e19d7053b2b697ca5fd7657eba8e03bbc19b740f7c8d53de5d390cf4924b1a7e8eb91311ca7860cf2d72527a7ec68747beaaa42368ed59384a54bad0d40f9e9837113e27662cc34ca7700e80e5d81940c583c79058b38afebcd86e02dc2af2f9675b31336daf3586d1d 0 0 0)
def q108 : List Nat := eval% seedRows 256 0 v108 []
def v109 := (bytes 1298 0x5c2cb3823e964e9480ac2b0d9dc35f28e9e537f146cb65798ed8aecd64fecec1ae635a96106882c595d9c3fb07ef7cb85b52dafac8e53ba20bf92842fd021d3ceffc2098b623ec8d473ea77fb90c156927aac3a5acb2d1b789c1a2f5385948d8e70a7da45e896ace04b5abcc69be0e408a9003903090f93a42a0d660c6d7af075e02a26362ae10f5c46e00dc56ddb26eca3a5c90341fe5aa0525c7ed1cde9ec7b5b6042e00847535ddcc3c62170ec4064788c9e7cc54851eafcc4bee15c2f4e1407caf8d023eacb3600325204579ad9a92453742b385a9cc17f6c482ac4ded40368d85485fcd3155feba9f2b14ac9da16f55b6d39a6ffcec2294a179311223bf3b52af5a42c09703edab61696166101e92d98b34bf7e6c12272a0d95ebeb355058cd252a7a5b5cd115a07b9399d2916a33816ac4ed0c3a0b7f72a848d2ceae7b7c9f554c26a7625c68220ab5ca47db608c16600840cb4c49f452454b12b38efd78251ffcb79f18658359bd6f8d88ebb50f75540999c5008302334def2b18d2865ba3c86146130eebdf659530cc81158f4d18d93882649a51f502b5a3c8751994d836e4868622e1bf0c0947b4e31b1df9b3937fc9b504423f2e07d0b6a59cb6410601094d55a81c6b9207b37a7fa25a23bdf785000c073748fd16253cfeea92e40156ddcc7466480277f27662b9aa5fa2e23c41e489b4316f80cc22981ef3cfb818c511db4f2b7f04a245a1450d6bbb70d03d051182ce7134aacc0d02251f824da7c82ca2d00e3be01fa452a810175f1763a874a038e064b5dabff82dcf071663ee404ad1d3a53fa68066fd7d05b0850957c0b7fc7a27341cacff1f2fdf5704947f755c63997e7c51ecdcfb24b81b7d87fdc9bbc8dd62b63897980ed8e754b161c1a62c3ab674e1d4eaea57dcf10f25f6faa897abd78aa1cd494dd1350708397efc880074417bc744a1c9e0065f9a5e6ec9be6aade059cb12b6ebbf1b96b869427fdb2043094460b1260c2040a2f51743737641e69cefe28324765b903294cef7bf20482aaca73655ba2076a0f7f567dad2deb0a0c454264cf8dde5fd013571e9061c601c6a594ba3944f10c08d1c7508572cd5d95be9a36dcdd318f7015e40fc480681c5f07bc4a6386071e4607818428ffec84d50a8534b41d4b684a3210dcb94058d41ef959160431d7e0874df1963ccfba5b66948e1f1af49a236df630d703ba59970b5fd5cc2894ecae4f3a4f44324bb4086e973bab67312fb01b474d6020588fd9424305c9e14c4946276e96d2a57ab56bc356835ee2125db183079ff7c10b59be95032d71c8eab668355321c6e1b9dc03262a13c5e66c87059222f124a149be820e111061751e6d8434a05b90d6443c0e53c908531d7edeb971d26b9eaeef4f206f0e7a23c8415b717de1ec1c10e93667ace2c2fd5edec4c9e56ae74b65bac6811e2ca6112e27a84a81cbe4db7bbb21f59c8e57712e4a31f0cac496b56f3909f46e394ad00e1de442c1c26f3cff0fa848146a52566ee626bc0a85c22e43f3b0204f7aef6c5ceb12eaf02e9c5f628738e0474fc6350c2863ac0dd2355e8eb8bc1f308cc4d29df7083c35382702a8ceff66a89b39695cb2333b2b0158fc71d7ecebd769f9930efd05ef7d13e75082557fec2f481b7c7dea286b21eedfb4b148cd1bd30cd968f804939ce3145751f42270bcb4ea24efb8e8deb37cd1ed 0 0 0)
def q109 : List Nat := eval% seedRows 256 0 v109 []
def v110 := (bytes 1313 0x1b1598f9a1861bd907083e41575d8dd1368d170c34d97290a603d2f2cfe407b8b58e2cb4c05e2e7fdada63480d2eb69523362798aca4dff96bdd20209577d9abfef49ebed83fda4a6b27513dd4e3d75371f3524322b5e13c05f17c1a0f88ce8e14c7b620ffd90ca579ff5f7f26f4686e6d9a79af0a804016c8d4c492093ac51ac25b631154e0450b1ed21b23af2911235c4b3555b54e339fe083d27d6ebe7f3a007138eb89e85f0e4cc4fbe48a36a190ad70409d2461935f2592a41908259c5f88c8adb57bbf6e234b263dcbd58d208099003df14f9ec2d384457b00be594ad77e46e60f2e0d88428b8935a1613ffce9c0a8a5714b8c47e415144ffe249c7f5bcd5f3264499138f1de614de429b6800cf966f7abd7b183bd3b4756fd15fff32f460cde0a1436195eeb04521c0fed2463388c164caf8bee6e299f0ca573c913541c45be7365153b9abae6c4969773ea6dbd1a2cc6d447ad9ab3bf2c98ad561d28d82078b85c862ae2c6732c4df1c7531b42d84b4ebe7d1eeca508d5b4c0a7681d30f3cb3847a850b78b6d880c69a10cb8c89ac81c33b4b0a24ed5eedf0ac7fe4cb3fae6f99f000575027a4292bc06e4002c1d129ef290e2b5c490c2178c4102798387f5966f604030f605e14fcf964fad58e9d908a47be7c379dfbdfbe8a2d28d0f666eb61a424f67fa357f7d0990ab5a20abd774a7ed070df94b5b9a34148d17b112366dcdbbc5221a45949e482327b8c9b0b584b81eb4414da74bdbea1511ed24e6290d65a25d655e65c663184557c9c28b9407c9d4efc736e5307b1188d019bf3e52996e430a802f4f6bffe5c0484ab257907f8a8c815b634d8730abb258fc3d3fd62d150414990360746739149e2b830aabc74ad1b4098becb574a91582b9e18d0001b7a06aa3b86f4a6dd6733c6131382500b848330fedcea16855a89dae034fc0d91b32b11a840e60553b392a723f45e95fa01d8439d00af6acc05e2bf98829873766baa825fca5752391e9f2ea28369066fbd7054251689a16ccb6764fce0c308a64d19cc1caf979a3d6a85d13a45c3447a1b00fefc9a92aad373b95bd1edf157da5de869a2ccc4340592fbbe0422ea22e35268fb98ffe560c64f944d6bac83d1b9ebe735a4ef592db74a74052f763a3bdce0a5b26317a7eff6b1d8d76915ccdf979f0db6adeceb87a9dd5c3a8255bba13e181b0f1d9ee8156b102d93e32e2480ec5905d7d1b2b3988f45750ad2a917c15828cbf46fd9fa34df49ca6a2dae596fa6454db142d59bc2de3596c5aee986bb46319843f2021fa27aac2d34ba743b52ba729612e1e4679abc7f612462fac98235f3837442528b987acdff4d96edb21e162ff9336f6c987f12daa5db6ece19f10b0a04d7e398b46deaf024b55a0203cbb52233590888fbdaac64ce738f7b2e3cf329da5df695cd11e5d02d40377c27353f96b8b0464d7584f0003a7da5f76c559d8bbb40f95bd33456dc4f3625a31029071f8660e763f7abfff0e22abee1d763fbb510577622f1f6071d7cec6993a468d3ff1db8cf95ed8efb1e6b88f0cda5d7f35adec2e1d93601c8e92462f04959afddae981604e4d53f2989baa667f5f072ba75eeba1cce8a6e68616d4ad604fe78a663ae4680b944ee7d26543022b81bb29af0c1a4be96f9643f1f6e959dd8b9652105b4cb3a4de232923985c8f184eb51687bd8cb1a2ab823940820f55a97e4ebef70b31eb82d2a925684d2b2 0 0 0)
def q110 : List Nat := eval% seedRows 256 0 v110 []
def v111 := (bytes 1342 0x729f224a333988cdb27d7cb764089261197ac4d18f3a04f845b6bad744f2ac3b576d8c9b9bd11fd31784c313696f43fb8521c3e33828037cb5f680928cb06a70ac3ace6864c7708079e29e486ec22315c67754ecfad0c66d3436d8e0381044a157c1561155174cdf07c5cc0d5506b7babd1a8ff2e8addc3ef21a281e1a41dd7f1a714d0a5abd3763e66db590582e18b9572455061b3ba881da4e0cdae895e9b57dd1b4349d8df2a799e9d5d2b21142ca40069abba3e708a248520ab0f6542931749f2b390536448058d82dbde2b8f1862ab8eb07d14aa6f87cff5e30daa94c3d9aa6348ead864379e236cb662bdb23dbeaaa42ed614ab54fcbc20733254802ea06985e8950e4e1e2597759ff744c4ac8c8a2ed2e870e3360cfb4dfd8f0da88470fd6ba3aff54e67e6eacbda2e2da99cf565920b20a1753e88d5f99d7cfb781d214dd47ca4abd2374bbb7d379e04b446a2bb26d21bb38207e421c50a2c8b1bef0b93d59f421edde5ac2e723d4d2e631affd0efb8438db683cceee096d48446c11e0ba872178d1a5a75a24cf8629992229ce5c39936e8872e7e3332fa888879fb3c8739766b22cc9eeb1bf49610b26625db39d1dc21f9486e3c8814b2ebf614f4935fb4030437c1745d19b977c09076ab20bbe2ee11b8ed7baf8c8de4be354e3a9d7be816e3dd08a5ec24e28b6e58d6af247c262cdce2c530d733efe5f2c967dbe11684d5650c799266ba575c3174bf13f60fed9c761798f69fa6faaee48afc524cc5ef56a0b32f335263948c3a6b6d57c2f76e57608302fa684a40a92b17b76cfe04ec0cf45295505f30ce690c2af1cc3435476793beb684d82f889cbc38e91e777e833835d5cc875fd818d88834f4b92076c207cfcc3c2b2661e9eccc86f77b3669aaecf645963db9646e042d5d68c0a312812a173d477a5745099377d935e9b8325a2b4d55db69810a19c162665ebe961eedb32d56e32840a5105bf306b3dcf55b7376399b97a1dce24e7c0224cae0f17f5c46946b6776a7bfab88d23a9873966eeb586c6fcea3b0c5525e75cc1bc06cdcfbc9a542df283b5b463d06aae2eb3a739e220a3f0f952fd769d743ddc77c5a5fd22c33293fad1d7b70000948edda424fe4970cc559ca1b44fd88de45324214e09a41c08b91f7e1eeb6529f26624b989ff16583ef6dc47185b2b737ba6acdd97850d0551f5a1330a332256e9243adec51fc0efd14f9112653ce62b753f742b75506a54487883863da5ef2a2d0159c575d724f666689eb01466de243380d547255d03f1c3b49d34ea2f7cdb25edab42542c6088b3eea326a904e4a21712526ef027c962ecc2acfba0f5ba8cd214c30c70863e2f636b337125f465c127981a645be06411471bd96738916275d17fbd436688d67b19096cce8edd784433fce759f08228bf1b66c3e059fbc0f235ae77a60744ce0ad7d02ababf49e8ef55bfa3462921736ccecd3e432cee36bc43db24d0a9def43b7c3f370c3047ed9abd43ac007a99a9c1d592bf04653b87c0a29f4c55936734415c118b66f7d86f1b1b3e11a1cc87bc42f2bdbc0fbc54cd8748f3d2c1e6998d38dabb36b747ce5367384cc64f7ad8cad781af8be48f14088dbbcec6a87634492e95f0f1868c451e912dbf76a8c6de279061f3a1bc57d9a48aafffa610ba4c8e78130cdfcd11fd9ddcdb821b55005f1f9415ce003c7b142775fe03ccab050747095b721652c048fc7f9d36211a6320cfa07a3671a65ac7724313b1076b74ee32d8af130ac90b0c5c987 0 0 0)
def q111 : List Nat := eval% seedRows 256 0 v111 []
def v112 := (bytes 1386 0xec19052d127d1421a4090beacce4dc1f341609c91908591dcc47e11d7a3346902cb57f3c2fbb0cb0473e563816b822df53fc3f2a48abb6d2491a9551249678bbef5ab323e44ee67e172866e02ac96ef47a074456f3e15da6eb151aa297b180582e61fc398e140a1e82f25a0752513dcde03f70f88ad53004233d8023d9d05cc14329026090fd1e419b0a5cf8d34d4559aa4ba864a3f9bb12b23e6a488174e829276e68c6186bd31adab6471d9ecbba8dc1ef4ab1bc779dbaaa5118a8a5ab894403031efd4ef119f101fe5ef9420eb74dd0f3284642ab8faf5024e93d30c8a9f2dfeb45443db4516b714d98bdced4550ec39e550dfcfcebc62574868ced17f583f5f1a0c9fa6f53bc1f4aff4e1b07b5c397f5e7927f07a48193b705e279c8f5161f8f7b66f322d1118f5307bc2a0a3ecad49e5bf095ffb74c7612907d08397cf15434f16846f02e8e4095b419e01250f5e367d3c431eea18460ba0d187cf1baee79ab37133f7ed755ef106a347749683fa8d367a661dd1a0503257da589d4c9d3b385c1e3edb7052e4e347430674bd62217a6701bc7681576048dc7f775b69f631246c175891bf114cf6c80c498e108a778bc177b4c808439993e7d04e41f8f03d78d9b44386c63907d5cbf2d88483c64ae38940442a929c95ffcded7f58da428ff6effdfc5b0e547c2613f809bdfd539dd81bd419b09f0eb5a559a92b5931251e220ab1b3c2573159392c77eb956e2d82929a58ffd5939c0657a94233e9f0a05e3f528443651f7c911aaf27f9b1fed905a8c7c7a9c0206ac23b138269116632415d09c268415050e1f5568ed446275543df6f9d9c910547735a1202254c2e6d14335d2049edb1759c450e039953fd441782803603edb57594be3a37e387f6b0254bbcc47e757f2116a880c5a0de9b37ba94001b234d0b17be4084c501af9303ea45e03b6cb4ba056bf5864a493fb484428743f5180a78168de7513ce39e15a0d71c195b962a04859382c5b0725fbced28b310c5f2449548778ddd51bddbd1d7cfd6df5bbe2a7f1a0a3db6988d66e6212bf0999678702d930f4ac67ba5906ce3f0355b7388350942fe15a15417da71c1445ae7e7102240779a9c65190c3f2b51610526e674f368b9a6418bf84443a400806024e8adeb9becbd1b33d94d3452317a71ebd8fa04b252def03184ea260b5fe6f18df04398a66fda48111c0515ade3c508640c09940cf72264564023effb96d43d1452bc5b234e3ade1c7a2b79f5539a9ed854c7dec0b422ca49bb4cb0eca819ac2d99235bd311d96f4ab7a7b57c45ad822bbde3c45208479099cc0048c0f6dd875716b86ef7ce878d2c56b00e5403e2fe54a6ea1d3430461f63d16cfeb870e684f342795f5e7a95c43dc3fbbcec9b161aebca5ff420a26cacdba0b9ba05cd58aff3f6237337e2bfcb8420fd1cc3a509094086fac434f16ec620b01feeba7fdb1da18ce38b8e7609cd03ac76012b0ed11284b5ea7e032a750cafefb27ab63129cc1aa8b3fd61abf481f8455acd405135853fe7f0973be188de1123645c25063b361a2263e601b28ce57412654825b2bff54a97d2f708175304fdc07aac7a8d0e2b2345486a66e1ef7cffaea29db4c2e4bf2065ba411ad6591a2fb415e58235f65612bbd9aba76d6168f67af80477332da063a618cb79170d783bf7ca7c530aace75f0243da79033e768d5113e32f378bcf5745031392b67346c9f6ee8503ac1045e37196c34cae880115b87361637e2e77f89c1723fcf6d5191dc5ff37ee747bf4618ab4bb799b94c51b7f7f775e7994d813cea8cd92247a058f74a41e 0 0 0)
def q112 : List Nat := eval% seedRows 256 0 v112 []
def v113 := (bytes 1355 0x9b519f5d55f4b5bfdc53d4fb3e6940667aaf3f11d4230c1ea55970a22a4a1ada6d3dd88943cc301e284df871360f890f72ab79ab8abe77cf05339712292481247c902c58ca804197b38d04c1dd84d93341bbbf74bc7de9d6a959b68fbfc9c4bc40e1e41a117eb9b290d9aff546ff75a2e11fadc5fd883218d0647a754732743df63c7f689b6e61d1283ec3b17fdc42e2d237af65b17520e97ebe514ce3cacadefcedf5b5974dde72da45f3949b3c71ae3c777cc9754db8194e7954074931affa24dfab4d453dc8e5bdb780baf4fcc0baa74d0cd68cb7d06e48b8003abb7ea423514af703ddec5774a81e0ffbb459985e8445b4541b80032b6ab01bc4fa79ccef9800ace55828551faf1a1173be64753ac92949bbeb41802374ab5946472332bb4cd6e2b62a5fd6fb1ce2017542454a1c25dca372f33e7f2a6747335882fc79dec89ee5fde83e7b0c253ab6869250c07404a86b414ad6e6165db7f4e0ddad9a7d615eea9c1d736e9ad4692c080e39a931c643a3852a04b7d05f5212217edca0986f6549f378419ec5b1821222fb0ff96cecfef2d4090d4fbd04218a8eeba2429d8a7370d705b6e8a8f6642562c5f2b400bdb32592b039d1315d62ed4fa14d40ac138a87737159cb69714bc7f4b32aa2e6f579bde40ff109255f49f590019f6ffa9e269a267d5019e66bc5fe07fe5ae8e4ec9f8b6e7c079c399dded55119ceeea8b91775677a55e7f1bc1ee7785405d87786abd296d010ab724f234d8c856a9f216920130c1e11eec052b1cccbb4834d9d3fff62982f8a157350fc95ff829845decc113871c70b6c0ea54f99e492ca0b9678216fe37a38e6ceadb79be98e34b146907d2b875b21e4560bb08d6588034be84ed59ce762a8c4ee597ae5a063e9f4c74da8bee39eb50f9bcc4f37ea21d0de02be27c3d343244a79a69317343a2e7519c7cab87afe9e2510f9869dc2954fce76d3fe2c72fc78795a60e881a936f6acd994c2e9317501060fd47cda3f5e3fe7bddeaccda225e3c1908a90fa1729de6a75d302a1b0440c5e66d18daccad258aa8aa8f08ccf6a4575ce492ec5dd9777724e573fd55f03060142759f9f8ab5e303b4ac2f33bce48357131f6dc1dba77c7c37923d4e02e35533716981ea206ef1ac66b591471239918a9454682410628110f0ffcfff25a00d6d056a1d6cfeaa8be29ada47754326a3729e6c7304beafca1653d4bfa3865d1a084d7352ff90443932f644b049ee5517fd01584a4b222688b93030e5b37c3c024c30465cffe8aaa98289b418eda22e9fcb2e97c7a35ddb57113c8c7a5ac1858e7b5980c6b09bcbfd49544eb938975da7e528b1ad13bd917cb128ed8df59ec16cfa317f94410ec08682b3dd50b11f4948a302d863dd9b04745b6305c2cadf07bea52b5998dfc8f8e6768e426a208159b1b4235c984afe8454ff17093c1e8de9ed8cffa81fd16df9b20af1661d07b550e0e1b416e0705ec0f0fd3897b37cf74ecd988c7af7e50a2a64304b92458e4eb34c20e9d811e552e7cfb3320e235f6d728e1d8bf5ce9e8dd2a2dae33975330855eade5771ace62677cedbc3ad62b4d3a10d8ce6b764e9794d1196d4c6638f2339354f945e272f8e24ed2814d142af7f52ccf0d5a181bd207e60ab06d4fc8f3a9d572a3be1d4d21d5b9b059bb9ad202ec2a11d66b71e44a10172f9bd6aac3e5fb8ce02f7256f8b60efd29b946233fa7af11683854a2fe8a2a9bb2948fd99879ae72cb3cc62f7f882f0128bc0fbaefb73a847fb27f05ef8cc0b3f1b67a1d805072a0a 0 0 0)
def q113 : List Nat := eval% seedRows 256 0 v113 []
def v114 := (bytes 1359 0x3995f56944f0cad99b419613d98b70e90bc1a58f6984a00169b5c3d19dcd0750c8ff37b82161019a9483dd0d071c39fba2f5395bb2a3f042ebf76009ba688a368475f51b0a08528e8e693e36c9caeda2412139770a15951aa9560411c86ff57295cd2809531305ac4e06e62ef4273c191eb827b1e9622a7b625983ec2d0edbaeb05224be090379ad360783e1e1924e37abeedb4fe3f257c5b3070e1c81fdf5abc33968e69e4c79b284b0ba8fd5b1d1052655e41fd2b6401945425d40cd2ed1256faf584116dfe4774b27fd19fcdcf8a744a0afe4b569a29242e0921c3e7f108e0d39a13577020a1d2f0a9c50fb524a3e75de92c8b9f8c65f05eb77cca07319e729b622b480843bfb7bc86a61dd705f2cda292c9079de2bd4c8254da417b7864682246dc31e4b510531e8864fb6975c0822508da8b4e012cc218de94f05c7ff086b9739816290bee38a0c763a7c672322c6c82a7e2ff7cde043c4d4b8488d034e6688ecfd20564c0ed8cec5b1ab4f76d192bb5fe2381bfa031f8778508173bbb9d4c17dee1b4164f442fb1fa09630a43e3b636cd4669bdbbfc774e8fee8b0e586c385968d891bf5ab5cb300a4f43edf4e3a0a888ca53642cfe04f82020a857e82e3460c1f3af418cb6e97fa209507b192a270ea5ca193f8ce11d9bc55e7464a2ef5181be76c688e522698f09fedc6ac9c2666286615b540a067491196b292b2df189d37af67b9b3c932d63e6409b6299c99bad02f23b576592abe68c23a835a4f737e96e15112b486cd6bca68cf700bac306e34a3784db384c369bdec214e898a9a4aec1a9633df26a8fd7e23a8629cd39acf9f6defb8b9080cd5af46e04c61c10fa90b5f4702cdef24e7c116f0d6fe3e58c7d99813b9f8d46285abb08fe66cdc7356c7da87101786ae7e74fd0f3e6fe3f424c924fc7827edb75b317ce233788493f5531889bd68a8d856a4b0f5b3eca5d9b3cdfc1a6c140270db5b45cd00af5adacb724c7e6a629e4895e056597155cece983037335d3cf6519d52a47d9fe0aa2e67a1cb2e2bba9e77e79f845d5d261e2302fc832f8329c1fa3c5c162dbba342219689809a46e2d523f061f76149a80cf9e12f3e9681fdb711854c6d9f1b2e44fd7221ca15e98cb4e05c0a35fb6b5e68262e90ed4749ae122b5c34199292a7c37bf1312a7ad392a5fdf74874602c76a1a0a6d9a900918184855bab94f1aa7c715c1b37b2cc252520abc3b7b5204dec3db67673b3ded904da6de00726b0388b656ec2cf64bbe5ee375f7ce3533039d71c4b2ab5c5ca50047b8184f501ef1e301652627395561dbc6e4d43fd1197e757e78895379fb2968b4c369cb9e5bad69b4d0cf54c686b10691ba84e6da4a7af105ac6d5990a531cd4312f8c9fa539d74a2630b83860d4fdcd1b95abecd5e5d16fc72e70916bd8d0e3607e3b557468dabf0746b20f92f68c89df321a745fb9035f966bdd49b9e9a299fcffbfe8558a3469fa0ed2a88aafa6aa9379b5119884ba3c13a6b13093c45198498d094338160806420b6333b2a47104ca77bf062cce0e3943487bc070e7fd9a1cd8217a9db4d090303126fe99a9732da2e5e91b2a868822edb4ecfc50b69726a67cad34b5efad4a609cbcdbcfcbffd84ac3a51a621e9549473b54f7ac67363b979d926440983de5c340920f87e37d51976a0f9a8ecf1699f904e724bfabeeb6b29122e78a629752dc594cff85e2aeeb4f906d84c085c5257079bd88f98ce25bbc0f17f186947ca856b35af8b12b36cda03567c7e089e52c40f82279cf597c 0 0 0)
def q114 : List Nat := eval% seedRows 256 0 v114 []
def v115 := (bytes 1375 0x4a4bec9024610b45198e1deea3c214065b18b6c57ae5ca799777d9e2b9f7d496db6d09879a716300190306de6a4359bcff3ba53630dafb00ad2eba9efc3d54a4533085455c6f337beeba8984cb9af014cc644bfd2a5194f2a98000b43b236d85bc6b5ec5b01864a2ade0eb62a12610272140ebe3b3b69bd50bcf57ca75883c68cd75af02fc8e9f4da3102e4d3f6ad7125df9001071948961202ca12f1a979d3bbd0810b5323697c34707ae5e002e0437bff23e5f66940a5ef34d328bbb972b5d4830d6a9b1f427e9a273887efb58ba29a24f66a829fe99d6a705f3e36d6675591f1f8ffd86fdba4a191fbdc09109be3e44e4d839d94271508ce6820f0231f7a5fcf2ce8ecd1dca885da6858c1d898d465489cf9edeffe71a1cebfd14e4e71cca3646f477157996c86374d988187538a878a7b68e58b8ec658e8a6616cb40b60af30aed507946a610d8d3b571a2927266deeecfd86d0fbaf0dd8e778ef562ab35249f2a04f8b00b8d31f2d5ea3cd36a317eb597cc62bd7e2e9f9ab34a11413c67c6361995ce845db362cdd1e7d4639b8e0c35356a642b23a66c9f051deea9aa53151ea6bd3d123b087cbb80b39789216ebf4bbacdc674495f0c9b334ab4fbfdcf0ae89bdfe93846144ade2ab8c2a307e4665bd8cd51b346190a749b72aabba41991f37e104c85215944eb17c30fb6a46d25328d28337c11b6835f1e4d2b070e28eaa4082747e4148d3617a527afe4d88edcffaea31e66d64a78b3b4a9497a025c7d96268f0e23969a5093f59907c4dee54f2c01f46e2b49a20397ef3fc95150b9a84ef8b65fe420123a15ae0bef8e0ea653bb1d804824adf842d87ebfbd382b3ead668759aaccccde6bcbe3474865e4e7f10bf464cf2d07b86ef42724d3f07d5d80e78e5889be68df3ace00da5be467805adeb680972a933fbf016eb91ff2cf64e4470aae6a7e14cbb5946af9e8e492c4579972f637b45a8a46808315fbaf580fa03c0c93f021e8c29cf5b582c9dcf1cb1e4e1537a0f1316099163f61587f759392c2774bb5b6c1269bd6cdcb01ba1fe7d507dc2a1219fde177590643fbfcb8614a546a4a99276b775a3c7fcf20828a988da8e2e889c0cc0e0170b1a3d7b2e172fb6e213a2f0c04316ea6fc0173efb5cde36a821da18de0cd3d90eb644fabba3dafc1de5064c6c324b94284ef2e4260ea9ee34182a67c44901a92925e572e8f5b1f6ba0bfdf1e5799c072bf273551da26ee01abdfa14ae1ecb4baa33f9de57149ed47b230997b19e88868c813b70c3a55d9479da29695ec56c0e07aa047492e494866d095b9ba52e89afd5f31af45cd55ca3eaeb692a1d4f7fff4fe830d4e908d964faa1e7f6adc8b28c8e3623679aa5aa28231087f86d5083a5fa4e506186e617f013e38269976979a3b7ee31c1c5baaba5260681ccd628d0ac88932d8d01bbd42a40d3f6e1db573812b7dbedce9be56da6d1bfc6e4c9e96cbc62f3b111465b2e26c676f95003933f94cb83c4937d18b08ada055b284edb3846b47caa2faf5076a8e4d4278d1917592a3709a41fc594761a34fa42b00d99f2eba72ab17afdc296ff51be6bee60e6ed9828f0b2ab7d33fa1e124c684575b41351a0c9e9a018d67eb2314351cdb5f45de68feca526d2fdcb9eddc8696d037566fb664abc2395311bced2161e172f8e05453f5c2f8b10befd006c265c517aabc0bf1587b83d402c2af151e8fac61ae06e65d8430763c0fae0ad2c8394c7802b5323812d08b5dbd0511c5ee2ea7471777151f588ad5b12e0fcaebb69ad6967e4c8d024c9d028bb9de4fed02fd907cc95a 0 0 0)
def q115 : List Nat := eval% seedRows 256 0 v115 []
def v116 := (bytes 1409 0x243553ed10e67ae1bfe83eff890cb1f1c84595b818201b85222d7086cd07d64e28beb184fcb9d800aab2cd5ea85a1dde766c8bc41312686ea45a17bdd5fa554f2cfcf6b58d01a9f8a0cec8d64c3edf165ed3e2a32e1d8130f5507fb7dc41fd0a6bf79a33bbc9d31881be7f163c2be0fa2e6cb3a732e7f2a743d05601420eae64ad2f9823e674c76d0fc40bdd092bab91169cf1236a557355a1c4f9a7e1051541e4e9b72321f4843862fa4c9a0ae0e03e1a4cfd83d7020d05fef9197201ef87e9342ecb548bd8d983c3f905de48a0b1abe6c16227b504dd5d689300a56c6224cea4de8bd08fa09a1e56c873c1e7578ba52396ce30eba1209f291abf80edac42471bb530ffb802b622bcd0316fc9c119428885cab9e69fcd66a4ac5d58ddc429f5f04c788fabd3854436c9333e5efe7a9f902cb1262b4b21c38e70bd6dc4624de1bdc216a113ee2c82a03143aabd5070fa1bb123972f8d3cc66fe70e43ea35c6a1b9590e9bb3bf1509bed568ac41b63f0182cee611bf41e7c553bb52b0c25109e6e792497e40e8d9ee2c50a8a6c741f9966a6865a7947f8edc6ec12946a21ccd089a55622166314d8dbb89f91c5b4005defb953e6b8f688f7ecf4ad516cc5f97492f9ad67c4005c26d34b2aa28c4d15eef40a15e44b2e0daae56743743dff45cf06a31c560fd7751ed2bd1c2806555ed99090c4d19442e294a7f3749f702c321b81a59a73cc9e0a6f9297f8735958422b5629ffad81fc3601412ab385a77704a1f6a8fc99d392e22ccd8b06fb1f676cc193b7d4c4ace524f7e3d21c9ba84a29ddfacbe49c308823f5669df6f7aa2d956a606507b60c8d5520b9c63bef85907b39756fd02f6a564e18b987b72479bb51f2f267df75b112080cbac917257125749fdba1c123f548f0c7c01fa506f837c4acec7d8b97db6d5b9caa431efbd2823c27f6d89e1b5b8c79f7149be230348f25be1226291f2cf082ca1f66a4e91cac2c8c3740aa283a3d6df9c736cb18d8b5c543005a8b4b8ee27883232f7fc854b562c7f68f8dcc69fd0b5ffa207ed07c01d53a8ebeb7729489d8d82542b21fc5a531c67f2c87289a17a0023a3b1fd05e01600468992d952c6e346b8d1640f650fdf324e0c35e534c50a04d3417be8e5e0ee476a957ed9b1ff72d7a77171200ce0fa542d1a4fab1b91ae95f8c917a98a1eaa01ceb95ae70de52ff19a65e98cb3956dc0051be7e78fcfa5420c49d3b7da87a1e4a139bd2e094574787b5f7bade6e6a0fc30dbb3d57df43c532b132c1afe7e9f44d65d2ea9011ce5cc45532b6b1abb79ad8d18c61f5ff3dd4dc5c608f48df3a40eb342e3205c130a7211a7121cdb366ece93cda3f7a78c65d43bc67c1346906329da250804133adcffe5b230f1db23bfda7b981eaaf97077fdc0cc4265e9e115e39ee03a04bf7a1b27e90f937ef3737687f0932a053ed7847e6c285b5248b9a0e676767eab75f3fff4beb5bed54ee2fe0ddfca37c20235b73e51eede83a5cbb78d71fe1877576e7ee71212c9d91492c5326033fe14308bef4881ac904c789fd250f84380fc601e3c7eadbc05ed6227cc7c9457ba706ccfdb9034f59dd9b95f16637153fe80c79b77c36b08fd9f0f21be64b350bafffcfc668a923a4cc90a54497a5a10a46f14ee120192d428751b2f7a60085ea05f2c36b6550c1b552e983a55dd2bd7cfd65b892df4d341723e4ce89a721b0c390b1deeeb51104fb8474f8580240f8ba198c7861ad9fc33913785ea2ed823b08f7d04003d4e76484c1d89acd11907c57b756a98654450cc41b8503207ac0778a234f154de2b8e3fb5150b63559ec303c73df68a0362242a3281a4dcfa8de7abdf5d2c9f44c5b6a7fed48e43f11 0 0 0)
def q116 : List Nat := eval% seedRows 256 0 v116 []
def v117 := (bytes 1362 0x32938bad4d10c46f61a0f25757509c2a5181b29dae807e8b7c999c38e70a47cce84584618a996740de2d8ed92c631ea6a24023f2bd7d8719418dc8ec8e3f8b1357569e03fa809be55c46a71fbd24857103252d5b1f805980130df5ea9904116d75be37615ef937227a2554ab3fec6c0f7c7fe27efceff2df798fea2c757234ec752ad291e148539e8d426a7dbba797c8a29ea347ed30d7e97c69308c906fbba82586317182834901aa7950eec7ec7419020149129c3a483d776483cdec727c4f2126c0e3602a15a5b18b66294744141948ddf812d99280412a988d3c2f2ae5202c363a8d489e2499b6f9e4326402aa0bd364c5404275c958ea0cd47daaf8cbc38889c220403d5a72028f9fc1890e6d1dec760780f8b7ae124cf7bcb09a7aba73376880593a06c3b1d053753a26b41d96c8d27d9a02ff5ab969fd07071aaf641389bd64fcf65d37d256477aa822603e91c8a1989af26a3151af10988749a84981e329f44074b8a0c1b01ad37a12b2b9791b0dec977250ed1299ab99a15346dba0abf6346e26a1739c8c94d7b65eacd29f5241239ad7bc86ba1a2441fd2f0d053752ca48b9132f5bc5037fe5a8974aef7de09143420c1972b31174a41087c5bbcb7eec463dfb3d76a96801dd456203986e362345f925e32fe23042b0cda6bc7ef3b0c887b7569e9d40e2a7c63b80a91b602c52b5f60dcccfc53db7d3b049ed3f19c66c831df9c57f2982705fde027c91829a5d1c19927d42072b98cea9416d6da36f262d25d3051cdeeb8d2e1711c972655ea4308355dedfeb5f228e3a571d454522f8be8479d8729af6e065eca25b71141f674ddc7d718d4667b6319c2b9a504c742144dde09fe608536bd4f46c831c65216887157217c7e6941c8f4852ac765eb26ada72604a4870d9c5f6955c7d90b780fbe740628cac81f116ec92d0081b854b19557ce6ac715eebaedd2f934fc8de5b14154d575c45480dca8834e6a9c161c90c43801a40ac3035defc0c6fdc294f1e138038ade55d91b8a32826902678db8cb4651d1e24e4905334cbd0e6d5b543b378eb35a22383527e2f1795a073a9a0b94df42319fc9b333747a107f09438ee06c2c33e54a49228849438ff9ce984d861c83ce0d54f33eeb8a71ddf16500b48970133123f5cc46ee9d9ec70bf912a3e3702ce979e71af58c86c1af95b9e658ec8a9e89a7f870abc20adcb526b1b2ad3567bda16e4dda6de7a328c179417b53a819a4af091865892d196d8e490ef49736ab451f34cd3f5677d2321fe31107d3846e7a41813a8a741662e11dc5e257c1d83bad46ca437aee49585aea59e52ca7ff5baac2ede8a333d43b3a017ebff5ccf3720774e34d08a467520dd74b7fb8ab0ff5faaa13eb37bff44df235b21f3b14e390981e87bffbed59c1dd545399976a3a5a0a6fabf98a195389de61ca360cc652835b1a91f9187c2729e0902f2297f98af75c8e95e38b2bcd0e7e88ca4166dcb21852af0108f5491f4ff020ae475826d9122b957d79d31850b317d3977a9399c47456eb46a2e0a05bf7f65364b42768dd4715cfd2b1ce6a4b71c831606329eb007264487dc6f635132a7dbae19b8491508e47429d2915b0568c8d06d656b585a0e467756ca6bfd596340df7a2478e50632a265f5b88e017c84d6e40471d3c36efcce6cd1e2315209451c8f5009db265b0725b405b13350cdba122603b2183be1eace1f7260f87aefc2c69fac611a57ddf452f8b5fdb19783c1269cbeaee6895bb0695f464750e8c31c40ed9c044c217feadb66fbefae70f4875433 0 0 0)
def q117 : List Nat := eval% seedRows 256 0 v117 []
def v118 := (bytes 1407 0x389814c2c8572bb60545bb0f8327c2bdd811833a42f972ab2a86d752d11504de070531bd060cf62c4842c01136966769d64570fe1b3b2640dd4ded8e7af3e95d1d9d5b2ce3b6102fec1ffe862bf7277d359e3a81b9bc4ed56229a94fe71c5383e4bd2b7dd347fe29bc844d043a9cf9062778d68b55f349c0a96ee18e3de0defb14639c6862b9bcec4b1a3a8549443fa330c7481979c8cedf0d181609d6f42570133fb63a1f1f6eda37ffc5f9afbc1a51a6699ae1741dc63977351728598a5e2a25a6196ad90504ad02913b9d327de6e3452d936ccf00b35e8f3c86db4d260d167ca1dc858b76f2992aaef08991c1906ee318a91ea5f7566c8761fd20562f5f4f5c35b719fa0977e2c25028493f8fd54e5f2bfd27d4e1f589bc7567076c2542a92b463b6eedf16d2fff76bb012e263b2eec01ac71bd8c14cbca05112f2d4f380476715ddb601cadf9509e6579bc126d62a22ad5e88f42f59ab9fc790d60c51cd6cc1d72c89c5a52155e6ef5ad8a855b069d4810d89b22fe2b12c730daf966bd1e4ec188357c5c22b78fca76418cf0645b12f176d1a955942c588aac2e27fbec8a0ff09451860c2c9d1618b9fde9a5ce2d50879e802d158e6610a93184f12877edb88ef6f6465df5b690eb7121d4c5494dbb232f3eb95d5ecab6166613efc06403c4d724790d86c541797fb5fce1eb713a75e9a446cc3d8caa1ba55f79e37b0269e1bb8cfba8edf6faeab11b32ea54468dc2945c5c4ed155a9a84d5b248cd80f6a8771c6e8cbd473c23feac344a7519d0ed86a787823cbee975fab85d34e7e5c71d85bdef2f183cd769b1c6c9ed5d7cc2b9ee3fbcb05afae0551ea4a2545d925fb623ef44b4981fa3d5957a572dcaafd1ee4285d586fbe70c44bee0101e6b642d5ee862fe302145a32924bcaf13c7e6a144e3e1abc5129a8015b8bcf217bad7bf57e81106645faf52846ecbe67e93f0a1f345d2c400b1fc0002ba30463ba952aa479fc290034db14789580487efab82b83edcb4bb5e18960aeaf5265d449ef624579e6e5e63f2d756f203f9a4aa719d797a78a60a71ba74e3d7c2fea697f4d5030cd3a54506a467755a4a6378058d1f37e8080898a8d9261fa01af260308da6888621c30d2ad89084fa0c8c6851baf389940baf962e08091603ac4e86e715157085e2a158ec268dc5fbf34b1982a8c40e2e18f517afc26e45c9eee3ff00184f61fc59a5751ca411ef78972335229d6714ba6b6893189410cd127b62fb6ea186da2ee1cfc9ac04faa3b8f11b3e7ec913a2b82cf155a4f5b1d63391fe0e67c95a18e51c4c680b22d36e4989f906ff37818561daf393756f07544bdb64250193746bcc6807861f568acb8b23b42084a2b50cd3d4937ded59dd3c4247ce975d1de287f19f4b372b4f2cb5561ac2b3fb8aeb6022f55907ebf05d04d06d13e8467e8e48fe2419c06de7f9716a67a511ad811cf6d770675b91e7579fb7c136a235364bfc583e3004e45bce3825b64cc62f1b781cfdb8713ae29ddb1a7fe5f8b0a854752e4da108dad5a36a585c52c771c82fb93ffa60c989cd929eb4975e13610c3e4d2cb16cf1a95d6f9a8dd2cb3d1b0dd9d7a63ee4935c29b474ae0048ca2c50b91cf212effc318224542fca95867450c22192c6ceba6ff5e02e151dd8a6087a6d2260e0c6c947f062e8590d8a7e142443223dbdac1986144bd8b15aa9a15abf64c9e1a4c463f739be416961799f76f106c965e758de58be2bfe51bd1f62f5167564b738b582d4817ef920c23a8f12a375f1d04382fa49a399010002e68a20f3eae5226f1aa0d12b5c1517e801b0992540f8cf56bfe4cf2d6c472ea80928f41ec5a7f8b0f7cccc8537f9a3 0 0 0)
def q118 : List Nat := eval% seedRows 256 0 v118 []
def v119 := (bytes 1381 0x6aa9878686aae7f773cf5efe34dc6f1d363b41afcc4f2c874f904e355a29e26f65738f017e89171c10898f5451ba7c76ac58b8500b4786dc87e71f0664d34e7e86e15849ce2ac7158b49b2b5907b88e42c91cb2a416c96e0ad8e4388d8de9a63e913d76300680b83047b2a732ad17a579f489bd4c9b75f5fbe03f578aa6f9d9555f57611449172333bfdae45cf643122168dd8721c238440442067d12475a260147c4c288dc45f9504ac695601d1111968973e6f8f8f7edefa3b9c1199cc5d57a372d4e89a67847e30c19ac94329bc9c90eba9baa5841646539a4e96c5e04199e038bdf4b92405ae2adbc8344aad4b6533f0874812c0de2f4e3cc57fb60b4d3afb78bf9622c19b25aae577f9e8b7a0fd8230049f7e666b75d29cd25346d3942435b2820e235f3103d7ddb4e220bcae0c71b7970bec59230959a4035a0c082c210a39651aad8d3068ef28ab14ed40283c26c9b0939584969f3e9bfc7ddeb2f13008677b8376a4d6563c6e26e8c01bb637d9278f2a532e400f43b8ec8747c88848951c6281d569e62c1855f06da968f76cb7d5ae1850918b95f749315042822cabec443947ee1ec17cd0a3ce8d54333e5b9541cdbf5f7d9c8ba4b1c6210703422498de4bc81096f8f133177c0ca8186fae19f882cb2a7dc6ebdd5bfb62be73d24e7dc9659a022205d806d0c29192841f5953b6337ae0edfdb71dae7d2831ef8921431edb2d412bb1162571aa8c79a5e51546ccef31b985168a926953dbd8b73e1c3585f0623bc1e367cb5efb7145016e603fa585737510b22e888715972aef35be2f2dc089ff41541f9d6fae6efc173ebb1745983a9170424be6ccf356999e1e2a00049073d4f41cb69bec45db6c48ad664a5461df27ce6daeaf2f8066a294fb198b788c842815215b56ceb11e0495316f99ffb94d875a7a2dd368207b5a870032becd0a4f970f765c9296b716b0922b9df36c6ef1fa4f21235829587f1d403393367ddf6bb1daa1efc6c18d8b5f91c71445a7324a7c32d1ae8576f2d59b7325d138934272db0ffaad242696498ad2399bcc61bf5a8d23883913b65a3ca3d6af8a2b0d2e2fa4fc335d0c74896210cc565e05b71c094d51dce551472ea3979b4672641924448e9bdb0ffe2caf32d15e4324a9146a53844bd6a5aec50f3aa89c6832b3def35467548824479a934c90ff976dbd21e4cc65ef8aba3f50fc85c96b835708332db196079429c296730588a8143fc3c7d286c6c0479d8c8d67672cd1bec88ddf1b55c6c6770d6bccda43f2da1b9dc93702ebe395535448597ea01aa1a17ea3d8ac0c9086e40b1ee3c82abe950666a27ca995269af4bb606459eff50082bf47038a83c7bdf2f5ff3901ee261e60a2e73f427ebfdd6aaec58169e1ceca145840f45180161729a4f1dbd062fa74ee493064ceb5a0b4446185748f3ab7734bc90ad6db55a402d52f2e20661ae705ab5b951164489b79e5b0b98428ada2d472a45bf53e6d8d60c065eb45a7bba151ceaf16fa6ee12b14138307646f09ea0437a793d93ebb7a1c104723366460822fb2ea0ecd1b10eb454e87b9ae8a6cf5d6897b60091f5911401dd8b379d0b4b919669d29d1c2d15e2ccee081bf0b4aa52339da7bf7da8f647e79f44cfcc1dd53ef42bb9fbf4a32cc1a11ec507b087898df171f023fb3bce63360c6020510a0f91deadb791243ca332070b31e9cd337b438a6a8cdf8619a6d806ef78233ca5c71d116d256a1181368a921a8f5aedcd6d474dfd6f0bb6763b3748fd0e6d23979e83c1435412605caf901c824d49f9643d3a550b2f9e4b905327b296b5c2c80def3224 0 0 0)
def q119 : List Nat := eval% seedRows 256 0 v119 []
def v120 := (bytes 1436 0x8f77097ae0b71b2441dc2b59731e264a0c680f3acaf276a9d9e5da0c33d624e0034ca402cb85c31d93e6e99503d083b88d479d99c430d471fffb9d9cdb782c551f60a706a186cf9f0faf7672d75c339a6b67bd89542176500024ab9d9a7b42e65299185e02a2b48414aa9e85cd0925ca6de5512207a19163f722e6f2afe31b1938b7fe8d180a99dbcf6adc6e68d55e6329ed4df8877faa75c12c36825d8f3187183a401e427cc1bcc832765b6e1f48db5951469fb57e0c8dbfd449ada89a8e535f49d284203ff57ce3ac5e46b3effd760408851b088b373ae08af08007d8184b93a3b08b3493967df15abd8a45b38e33ad97154b1256f90716f68a08604dcf7d626fa335aa4490ebd855a9850e16e14e40f8dea57cacdfdaf7561670c10f13f146c9a7409df97543c28cb9826d84afa459ed34f9bb5c65b8a2666190c690a33aeee37675ca7c315dcf7f224853954a38dc17f99086ef7613184aad28684fab4db40c548543ace3d1cfdaa4f2f0cafcb95c614c91947449564379895978786b744539ede2adfbbfbb008896c8e2dd26885f50049cd05d8c9e9ded4b7305ffc856cae80b69cca0f5f2421d0323d3b046494fce0d17364278bab67592cf0330d7e72fda4f17d7367ec2cbd4a9707f0f0000e4c41379f7387e72af8dbd6b997b51f80bd9a995ae7ecebbd18f5545e89d54baf427f38b452ba5bfc02436184d39b0507baa870d6d6c7a5ba7b824eee8d5b6bc5134bb47044f5f8edccc8c34fc71d21fdb3a154d770595d7ab1de3ed00582073274e23cdf8137c8ae9f5e33f1066e1226ad3f578d3eb6e9b7e010af61b35913e8fbd221539a3cf7c35b7cb263376bb3491af304fddb315713dca12f4ebe0320f30a2aa21debf123a4a736c1e75209faa8c3f8ede0184716c0d28bafd32e97e15909c2a39c8f6b58de5e07efb073d0906372d3e6ca1014463502482deb45bc9c51f89dd2396f7a7ddedfdc48b7738e9ffe14c7257fd8c7672df1aa6ad06e744c7bc36723b9a254e84b467de129eaa4e9263d8304a668f994a6483bdfd13fd50af0cb24db0344f464db380bd5ae261d8ce795a131069f01327d4ed940080548ebc5ace4c121b872b62db6528a43526ff10385135b1e4681fc877662443472c1c2ec5cf2283baffea3b1d007e61aa37caf740068cf21772dca1c2f5e6f5f3138754f0b8428f5fe8cc0f01fbbd6fa6bcc7bbec5aa81a5f7a26ebfa888f865bc52cbe262cd5a33702dd4dc53016a56841e5c6954a3a2f8b7df1518e348f5d3f23e2e03f441f0e6bffe1963e3f2043cedfb2125902913392fd3cbbe1484bb96f494ad3c80c513e3caebc50f85f11d73083276daafd13359f550c8f896cfa1e48e5446e0da14856990f0b3f9502436137c1507c637bff045b6c98cb1e4c5145f5501b3b4d33fd281c586285364f675d1960635954a487edd37fcdf3b4003d8385799968692d46efa4e8953a1330951208d654f7d4fcc6a90a85cfd65973ed8d1611262c2cc9ed98bb8fefe606a4cea5ed289f1d53102e6cbbd10505a6c14a95a939181911bc2a060a4ddd26c477af4fa85a5ed08fd08f4eb9bd6db83effd0ab1d4ed32037a93608d66ab35e30c3083ef8de55704556e2c27af89344acbc81f3fa06e7efcc9a8a42dfd5387f5d29beaa3109dc4ea47ff728676c12a619e40efbbdf0ab2927dd4a5c30bcae77dc316eb252ddba5de8c59f8ae1c0671e01558cfed30c6286a510dc33828e2b38214b924b643defd9a27ae08a8743fb86fcb6e051e384d5a448874461ad828ae77e5188710b88fa96681cf557750328e5cbeb7451a17d076feb3044d73e0f2bb151af300ac68f58c362fe5176b9b6bfac2b0acecfb501a2ab49f69f218b5d8692bdb0bb638c3208b301f8 0 0 0)
def q120 : List Nat := eval% seedRows 256 0 v120 []
def v121 := (bytes 1496 0x24be13b5dc618363f80c911d05a98900e1b32f5298e3efa7795f594dc6c7b1292aae6289475156cf622622c5805caa3cb798ee6cff196ed010e47e2474acb8813cbba24114e28e7fdbd019a514857bb476e514ff62b72699ce0dad527ff9ac4f897c08a4b9ae111509d144c3d6f9ceb9de3af7ed3b4c54105e5a263aec2b10518a041f5aadaf064e6697d607e5c8baa9ff41af19a07f0af360647abca802b8e48c07a9d8614f72ea684255eddb52a2936cfe5a75f3e98f09aaaf9c66ee31c012df867d2cb9fcce3ff86f13318ba92e4cd29fb3c8df0ec4bcefa4acf8b213254c61f0491e859d3893ba065b6ac201058705f7b5701efd2b7bb58076d01b5f135875ba0efaaea7cc6a98f5e6fe25d55e6e0e5f4e81e4fc97119d860a73cc98888c7add97e4ade01ffdf10dca3d945241992a7f1c88c43f8f6a8e4896dee2689e4cfb7fa231b075dddbe08d70b25dff092ed28cd176e739c2dab0a7aa5348d873b6bbb74550b22f5ee5701aac21f9cf0580f12f4b2534f53916f75674af2eb32936da190dc6bb204134c3b2f0cb041eaa38b998d19ba22e9da1281dc3227c05e921d174a9bc300c2286bcdc1bd2681d92629cb04e2fca3895fd9eaf389b7d263a383c0817e789a0fc7ef13ef5e870231ac21dadee2df25859795a68d05a02a44e54838a2b6ce11f60fff354b9b51cbc6e41188f20a8ba66e5cf8e50c7c27a2f9fc7d0f1d4f2a77f625458086e6def25251ed6e797ee725d36c4389a821e59c5133280ac745e75788f9607476f9e63c39fe72d1c0259f642960669acf1e6876235f21a55346c7f70532d2109b67dd8e27d80731d6ad53f7da6b81df8e4e549ded8d8fde4747f2add74fc54492c1a4764b2ad8d9d824522f4c9d2a582d8b85cb5b7cc6a375de3df4e43332fc3acd9bd7ea154a04e66bcd46a17eaaeb66eb88a47bca0e894e7379d420eeb57dbb8cf3e3ac5a0b60213ac2ccfc7bdc3c6401cf8b73eff8c01a70388af0f173041e505d7b382cfbe92f1ae2317ac017770cb7fb0299db39b1d9844d862af66156bdca575b15cadd7b520bf971156a3cde8684b4a8e721c96eef0a45cf72b60ddeccd175b96ea14683dfbb2b0f0a780c52dd65c7c1ea15ba037730d666a99051472a070f760a134355c1fb9e815061f69b6508ccf601ad1ba60da3a55a6a322cdcb9a89872d5177243cb876c6531677b65c175787ce60c7d72978090151cd5ce3d62d35483a56e0600920e3fd8c14cc5dfefdde76bb137206519c8ff6c1442f23e17cef4f09771ea31bcc952f54f27e6930e5b4b8d567dff9232039962c51667243c14a470ec88dd6e20d039473d58c03ff5b5237e81611541c33049e01ed64d268a56dce885ecfdb5c310bb08469598d5e8ebfa6585f74fb1a6c2295b7557fc7086ee2265fe17688ac8f1021cebda19c9a619280cf0debbbde770900f97890b0bf3f9e2cd8c23acd407ee41f4600a14fa5085704970cdf4e7205d48c9822c922f0e6bcd9b84bb10a918291a9382100b94169a7670149f49402090677813cc5577d0c85ccc1411c211203425f0bdf2d37350bdc15f6482eb06d330e76afdfaae46e4f8a8bcce0453fbedc2044e507fc00d6e48cfc6441c11767970a6d976df9db09454ef93c27fa3ded3c9516f41574a1ce566cb6671fd92e6ba2ef85ee193c74741bb1b351104768834c9d3b1f36ea71d2d56a201669200e19887e85c90200fe5063de0fd18409ed2d459c15f9d5b34c3f0e101985ecb8ee609bab58cfc1e1db7faa11225b76eb6c65fbd449fe1cc7a3cf9a75d277e812acb2df55b9393ef60f3553e8cafa15ce023617a1f1cbfe645ec6acede585f6d3a109444aa7f68701360c6baf5660fa9bfbc7ec8d09e91e511acda283c7c9ebcbffed03458e67893c0bc6f3e1e2169485628bedca97a6387a890896560b207285e66d239773eeef362f32140310c44e2f7e1cd8c30fbe2bc30808c1af9df 0 0 0)
def q121 : List Nat := eval% seedRows 256 0 v121 []
def v122 := (bytes 1481 0x9ec67cf2262193daa18d7e26f564799a4ac34b84dd08548728260e2856683616e4cf49577a10f6ff6e2ffa66cfedb190f7ca19936821efe24fdec2203e6236fcb6b2fb8f15d0c5947767d57b9edb128ddacb61b47a5df8811a9b60f2ca352034353834ffd3adcfd2ab911bf1f280f209aa78736fbe04c1ff52762a0018cee93718cc33dafaab5e1ca113ee87bb6781589b13128cfbc2a2c19dd3ee46bebc88f7d8221e8a6cf67648d6b20c25173ebf21685afa95725ed1259049a6c07cd367ce323ff513861c6c1c79bc10d4ebf0bc85616e4d627196d83143b5969e0b112ef97c163ea0f1065dce64f20bc4ecd8355475ac208a1027bcf72dac5698d64bf664c7169e1ae62d095f7b2f1c7a4ef02d5d2933862afca3d08332164eeb9a405e59101c27da312c0d4494c2b581c588ddc407e67cecfa813df7c28ea22a13f851d77055c8ec3373660ecc1fadd6668fec29c0cdc7e3c2e3ae17069408b0dae275f5076a99c47c833e32cc3a5d88d6a66c324b272aa77b17e8380d9118dc633882bce49f9c0dc2b0cb509384f2b8907a158d4938bf0c949c76ddb0b6421613e42a7db23fd9c0c702c262d75dff3e7f7ff906516504ae2d5f091f8ed8bedd3cdc46d69177b8491ae4a9be506122e98a9d2af487f3eac0e89c5660021d0c56f745c23d1d5da06a4d06c4875554fcccca6c3f42113b591669b99f2c0ca278037810cb2df9a0f0445eaa000ac418521cef89728fe4529b47ea2debfd6eac2d1039e3cbd61bc99f5c2f7de5dfd3032d63ab86bf76a108eb76dd7f789d6d17dca718da474859af9404ee91ad3a53f02f1bcc36ddccb2d47888ff6cd6661ae826da025915ba09e7aaba3f099a644af84313285c5a19a3608a5b9d6f8ad8c5205d7e1711b11535f12ae36f62ed63ef863484fb0b08b635c79827929176ba14fd8f2298dc88d19f268244094ca9a592faf12aac1a8a46c1177e0b15e0ef5e69cab64865080535f0de5b4d8cfe5d223f71cd370fc1c1ec942fd07fbab60a1be6f149c85237f09efaa8d6a20fc5e906ce1046a49402e6871d11876346b238426066b2a6c77f0d7aad6b036f37f927fc944b666ee6eb4b2d977c314e856b754882431061bfa9bf7c9e48a09c77250f2de0ebdb69a41662658d2c44a3e0127d5969c1d4ced7b71405ab71d5e1c3ae0844d3a359fab8b2f6885a0f577c66e5111afcc717e8bbd00f7b0024fbe29b318a03420d157e691c2cc3bf324344ea24e93e9f9a5af9f6c8aef97da477f2844fdb377543eda0a2b79676da70449b9618ce5bc4eb52d1f096bd8b9b8d1fa40bc532c83a1a6aa866e63cb341a00ef264d73f19cce7b0cff615e7dcdb4b71290abf502fe543b9ee4388546f10c19d3bbd6d86d3cbdf15b6f629b6217c8cc58673c809ed82fa38e2a094c59602800f40ebf4e64905d175d018085c1a65e2ce5ebad3c631009a12a345a89ac0044fe84b60a8239c1a9a8fb69bd9bb1f3c608d8641d3f1fc115a424753c81936f2984412be7be1d6fb2e78af9804cb35307955bb5e1a1391ad103ee01958d0b04980132064c8470b34fa87782761bae8e1c245f63c6689e5f22653e3a0a264c0f7a1aa8488d0ad34b08c43a52bfc8ff8a43cceed868442907509e92ec633a672b605beb45db2d78eda51d3eca14412b55e88e99484c73b7287ddacf49f7bbcfb231b475c9a2d9a627cd030530e4af8d50018d34bb2a87f0c4c43f8d0937011eba0e786559939431f661766bb27076c061b550e6602153c262039f2e13e7e677c1f5dbc3e2f3e1671250104834a4850a47082535ec474230a0d5c3505b5894d17593afdc00d105485b1905b365e54841f8ebb4e190a9df6cd65be60f0bd4c991cfcc00f90caf6beb3c626d0eb55a80a8eaf7f32138f08eb7c1916f49edfe79c9b0cb74c0a3f2c55693754ee0b7519eff8ae7bd56513eacd0221 0 0 0)
def q122 : List Nat := eval% seedRows 256 0 v122 []
def v123 := (bytes 1520 0x252257f9800a8d4b0dbff20bb17090748337828b0b0873ab3ea24935ef4754be1fd130d11f09f9b06f90383dd51b150dd173ed6e2d4edd1e5610aaf77030fec6a282f3f8ae13196c3b3f6d206a03a1b1bf934ea603559f40cba5860be39d241bcd03dab64a44c5c90b0a1abf7108b950c385d69fa020e9b873591768163a1bdccb960872288872ab66a111f8afafb14245e4ebf78646db27296a3694cf46dc4ef28a2ddbd74e2e91ef084e14b51541e2a8c93ab79f806e01cb73dc6b86961cf0d760a3cd9598906ab83a8dd2434dd40282d4ec8da8602bab0dbd824164d77d2dd3c22ff828e577c94bd10a9b0377e4d84b4b54610cd29603daad601714ec177027e9ba2fcaffc8106d88dada9ad02d2dd7367a65b4e3d697a5dbc00b099329174edaedffa4476c1482d4fd4698c280e08af9e61bacb622640d0bced655836f7c4ffbd41857428233934416fac7f7d5e0b38befb44a0b76d2f17b4b91820ea059b27c2d96985be4be2e640dd6332dfcbfa75fb68db0be52f49943949f293452371ad453209aafe433b3c9c78dc3475c5c2a598ef2c390466b5209c5b2428ad1a13026701d7f13e99f379b1df0d939521d769fb6795c843f64cf7fc6d1a32bdfdc4fbc8240735a416cef6649a2967ef3a410f080c94ab368b7af7167a485f1d97b79a15724d7e5608378e78e1be5e6e132dbb14cb32c7fdf653024e9a1f008f66319b1b7a3a9710d589996c1c1078608b73f673a72feaa151af81d96d211b4a3f3bd8f331073bd1cfb2a99d1570764ccaa47470663858c6780065d484823341d676a8d0ff0267debc98b37352d9eb619ed87a158882c9448aaa297a2a1bf378c283be641517faddeccbf309ea235da86c66f85b2a1df02c1e9ff2723c82ea6eccf83e8781f5deb5943fcd9600ce0fcae4109f6cacdbc30361f9b1fc5240fd47174eb1cb6fe7d8034de6f66b7a38a3e3b2e687b12e40f17bd112756846d88f63963959332a3d4ab9bd6b201f7535be528b1019f5c3065433b2733f6661651764156f9850553f4d7f8b75a06ffbdadefd8d6a73893040d62e64ead329122054d0af998bbb29fe1329ed8ce0a673de25f115a09dc6e19431b8835553a9b3f509a2e6eeeaec72d608c80edcdb64247f450cb23136a51be030fb3c5011dc364272423411f11e25e2e408d57dd1d718f2c963fc595fbd677d4d5855037365313ffcf4b2c46d939ca07c9be3deb95e5c255d23f419ce17dfac53d6dcdf244c9431e91802b434b934a2d8a9f7eee2549d290a4f425467faeb69d6e055247e6842053716e3e2131b13690f05e1d76eab2a5a148ba1dc93ab0bf08ac943c5d9f97ebe3d3a88c11f43f734b61330ef096012fbff1ca08c69ddbddd0cae41fdec2a0b9c74e3edae7f53400e8c60cdaafde4336f315ca83496bf742adf55f600f846a174f91a2c7e96d8d8d3b5b01d5994508b0cf44861899e896b97af8abcdd56baa1b2de86c4ecdc8de60d57f2c241b3d3ba132cba639a512bceb1365140112d0764332d181556f6af91231e83c9c960240a25fd6c306d85088690f352c7b6a0bafa802d13d51bb2e773b7aca114ffa8860054bd5351f631c30c1b7387a4399ad61d2a5738e41816cd2f9be5b773164b9ba2ca269a1bb7408c1eafcad9d8d25e7b5d73cd2705c1b07a8c5fc335eaa6f6c2c25fb31e9257a1ed5dd1e6b87e44a9358c7fa06859bf6baf2a0b4db657100fb33f623a1881ecb1c6e340d54eb84ccc873b358326c38c6a8d625f9e8bfcc5fed675535db2a03f0a364c509f8d3b0bc9f0cb54b5f7e0b0266afb5d57379a7497576a9dcf90be5d0fc57f3d9179f207311dd0a38d02bc82d09a3458a134f7298ddb9a8dc9b493f5d5832b962c3a546cc39f3a394fc2eaea929910a7b615ab1981a17cea8090545251041cd5a0ae326eca828321f5d079a96e1c14203594f5c5a2a280958662bc21771ae1290570edef87385e01a1a7ed7eae8600e1434244417dfa0793e7c7456 0 0 0)
def q123 : List Nat := eval% seedRows 256 0 v123 []
def v124 := (bytes 1565 0x24215ab5b05fef6e5b61d32dbf91319da3d91fb30225c2eda06bfb46659b6d3b9e8fb57b53841d6754a47f71abb4c828ac9fb3e6581182cf9fc4f014013a5831ba63c821f400690b82bf706b9cab0e0c3206cf7882e6d0f668ce3d5b1d6ec809f8de27c51e79c53ce2b2924bef8c342bc2b23d589f64f5c0ba47514febd723286da048c20d1972afccda2a1af92a6c0de1b6f851e23e3a625b6f692881f14a392334c03c93527c1892b9778b1bf0da3fac2475cc50adf3155feb0db9f5d6a670875a46e9a4a081ae4ee98ac2e9570b576edba8c49e82d85a68231cc5534ae56bfab493dc484a5b6fb5bb79adcbed3d2bb475d8af7f9d63b9d828f34811fefbcb1704835f385081b237e1bd122f9da2f6ff6fe0fed79fa1e9c0bf03a42192b93c17f177773cf5be62034034dae8f1a71f5e2a493a85810e5973e74faab38c098bdb82565827a7ca43b89f6386aa50459ec6feb8831a875d169485ab5332568e310b773ee31758a5c65fb411884010e35dabc8ea83cc2d45c0c4cd6ee94a0393400223e211acbc246c4bfba3dda19b9d77bfdb2cbec8fc11671a457a0992e68898dd65468926dc7096af6bcafce228a82614759224ade03e9868c8c1a6758b7aa4380bd1d0d5481848ed2350514eb526937f26812de774dfb3f4db5956482590c93fd11c2b173e20e02bae2b3b31c7f152d27f4f7a375c700ff17886023b8b4b6e3eefd36d99ae9376b7f66820645ea16cd7979f26b6667e90858511ce38b5d33b9276864a3de3aabb9a3472912efd7b55361daf8218b665e75d4f95738755d9a776c8dcf557fdaa26481076d75325cda02a1beff3d1c54cd6bcbf6a3a538a580a7940694537f1cdbb84fd971ada177b540f88d8dc5a3cca23b1070f44fd4460f41d3e7ed036d7eefce3733a38c5f03ddb0ffe4d99089667ffc29b079b5d147705d2b88c024353b89cbb07bbe05ea0f818147446ffc5384d06fa3e2ff5edca37be3cdb4a4a1434e5bc81796950f4e6ed59054e81b212b8839ce3f0dfee60511041016cb4de3aadac269a217d304edecab7fdbaf9e49540ba40b1e8a5816373ff31e9a88d62d39d85a4f5726424c9781efdf683072bfff2e7f63cc440409e178778f727488bc4c4c8227eb85470dd6a2ad83de79090cfc61f2b23fbd2e04a479ed7e00ed716de72532c4f5897b41078fa2bf4530c9c4e0db5477caa154d7e244503933b370359de6144b6ae6f09fc278606f7f6c71d2be536ad50ac19bde452d34f5eae36a407cb7f0e0395df2885de776c440512942b2967ad43edba224e5ed355bbc4fe86eb58fd716441362ed57a4ec1e1ec5bd063db647c5cd1703146819ed1a3f994c3aa334c83edeed44793870bd31cd05216f4c19c9f918d9b42f35e3f371229d1b447cbea89db8562091f5c32f02b9a6b70eb1c7ee654b34f915c8c0cd6353cb345e524400bd334377148e9cac2c725fbe94e32d016b746306e6cd0fa2a8392d036a5579fef0ee99a2a3761e60ebffcf10b4780a6ff586eda8822f4151bf357dbb132252f1db567b3d7312ec114145c61fb2b746312a0130742214264988524e50736093f4c05e46104ee7a62e4a5b21d33a673d386416a16f1640f208f2c660372b58cc53bdeb8a85d431c77a5e7da9dc430494bcc3d4e355d37dc2a642364f1da288e5f0110449cfe682811598e8ca889bca4350c70d8385f3899241f2f47ce7cd050d4db48290c7e035eecf6b0de8295c53237fbd3154b2e3319117e8fc0151d3a23e0abf90b05ac4582be1391ff536e76b3a2eb96e5c6435d52dd33d5d7e4f1c9ba392ea90686f77691a7f77ed9d71466ff1aa9fb8b504d7879c69db74f90706a8c39aecb96498cd7f4a84812ac21a954d3001ccc20180444b43dd4de99463b5ad7450b89f67c076406ee0ada2817606709fbe6da5eda73be7e5e76fd0db50801db7dfd001d922cf1e089aacd418c9cb39e355bf0cbdcfe8dc422a88791294e18ad163e5d821ea06af5ba5d06b1692b81a510c7a89d6a77d1970c065ce581f11364263de6569c2f52 0 0 0)
def q124 : List Nat := eval% seedRows 256 0 v124 []
def v125 := (bytes 1572 0x7c22edd513e6638e63a4d36d337df12e15711342504e0e4c49c838abcaa80421cdcf0593f3b475f0508f05ab405f5d037fa866acbcd68ca176a0e95db8ee98a1ab7bb1af1bc9cdb3ff2d877a9f2506f7eed5ddd27928a3f795261ba47803f16c991709c19497393bfcc826c183228d9122bbe10a70780ca3b9d3d4c559b5e3b965d93627696d7387be684a7556f394d9b32ec48305c1d3fdf69af42504cef1578ce8d36246cd67dbdc6f89fa0b9d9780c2d89acc7780bda68aeeb107a3a46f647fe384166e74ba6b3ecd061d0417b477b7f138aa33050d5e90e272c2287285a261a7ac949790c159d8f2f3677066bd34b405a77207c5482716b0f3360bf53ef9f0159044dfb5bd3c4ef7fdbdf7ebe17f3100ce84598e9c5f035773398bc91219c94ea83aec6159b4dbd80c77810df57208f2eaadc16926330fab68c93b824ee50913c334bb927289255b1e48bd31f7db3c0638d9fd8334f3e7c0a2da2008b4436443a78d00f3caae594e73e04709d935a0659930852c1cdf68c895dfa610d36bbf243d0e901162f2ec3c345ab2c89305dc21780217822a36bacb24b0d6db12f83e32b8a326502e6fe3d90a158952c399455d9a078c83ead60dad6cedbc8a60a6ab3188fd70668f2ce3da0737ef50700a54ec212eb21bd695032785189bb11d26b7cd7920da26e309b5d8e31bbdcc8302415dbecc058abc5f762408a9783dec683f4d60f7ebff242164fa5a0e6ce78dab5161735743c29e762b8e1cf7219562ded264680dda25857a9822ac68dcd7967d75ed5f14640d6083540bfb9f7a7e85cf6094a86124e9ebbb5c2ee2cdfda7c593e8495ac394d187a31304c04d4a0c3328a1247e2c10b0abc5936cd4ee71f1d12c44c34435240eef24454ea9e49dc0845c092b92a654e822f5098da0aacee41b5999ca86d5486e294b08e50348fb9191b6a3fe8811dd8f362fbc26d686ec3d27f2416da58bd1a24c99de7cbdeae14aa90962cf439c19bfb34459c1677538fd2932041d7a39da352bef205ad9127b42541703d59ef725b14992e182c3d8bbbaf8a997ae0c619784cfad76fc9fd088fa3d01414204dfe078467d15f9daaea9cde61e1624c224fe7a247ca55682d3661a2cc5b4b0ac6e5d05de421d925020c4ee3b8b5fcb8b4eec7136ccda7cfcd29dadb2e29febc255a0087a587446468b30c7e678ec6ff758607a34b741d27243114c306539652c8118c8dd0830fb4cd1d2a6fdc0e4cd23a08e352a711c68bdff9daef8bf261206b53373bc10d967ed2ed3fed38cf3149e65fc7562c0aa45a1afc77b79d21a56e6acc8fd5553ae8e24e64d0e9f05376638b40c7c3ac80ccabf76ca847a3758b0997af500ceb84b8f787186e6551d07dd240076ebb1bd50cbd6670abd60e6a1ec637b6296ec91be548b1b30f9e7f799c9066f4f1bd4b5fa5876316143f02b544e59268be92fd74f1f6054a38d8f993a3093ad15c68f5567b47938b9bee20a68d599a19cafb421df75cd71ffa81816bcb777f5113ca43b2dc85ad0af2c7b05e3752e35463a5d44fabaabdbf6828da0b23b82e0b7ba5905738fc95fad05b1b6db0c5c3ca08eaaf9d36405b6a8793d9fcf1f0f432a072a8577cfcb19cf5ccf000f3920a32b24cf28c6b33d36b2c8d5009d8f332e3430475bc5f43dc7f8d9df2fc02c8aefc0940c28d44c48299f64bfcd1cd44dc461c67133c85b83fd7984d0d7951e1568a135caa895e1c692a74203de432ec064eb7820978d990be024066be7161de623d90632324c07c2267b5cb644b0db1ea9589041b8417b23cf0fdc494a4a1759014cf08d531b57fe0b9dfda867315f5431d0d25325aaaccdae89c9a72cf0226e7d06f0401e3021849bd6f82f0f1d9afcc7e2671585fd4b5a7db4c605103c489874768ed4a7ecbaabfe5bf94e25ea360c64efcdb02ef9dfb7066d3e0284ecf16eecc3d2cec35fb7047e4eb9a40568de24fd6e312c212f70eac49e9ab53292e4e6d0e74bafa09a054f1151a75a072459cf3c468ac8b5d37afaf8efe88ba2e834800a71248060511ee98c24d9be7f5ed7117941ebf263 0 0 0)
def q125 : List Nat := eval% seedRows 256 0 v125 []
def v126 := (bytes 1634 0x3bb821482a4d876d850ee486a277ffec1fab87db2e458c809a9d922576b44e52668d210aefe0c5006a0f6841476245d4e9381fe7add3c7a3198a0a55d4d7d9c6c385caa10b5ae2e7370b0b218aa9efc29ed11be599943beab05a66c413b469e2550e52ef63df8c011b936db949082dda5fe8ebfa778f9f58daeea9e3d3445193c7ed23dbcb53ead1f5804f453e7706f14c5e36304c0a2105340422d4982fffe5f9ad4f14c42c3ebf5812c55bc6d8e6bc58dbf046636e2f7900ed3a8d308a57a10af1227620501757191316ca905cecef714a3c79c1136fe1df88dcc04958e1efe1662dc44881d59e64cc22c74da9fc864c6498a858e7bc641de6f1e20ab35017071eb27347c00937395e193e583148477a3f6d445a8e72debb5053821e0d3200f5d0318373672ecb183d78cc3bcc49b31a46209185e586513bd114331b5b5e67d207f52e87cdc100311b646a7f0ff496693350c87a13a72e3799db17dc1a4dbe7fc11cc369000d31965dd8da17cc0124168fd757f9afb6695f7abfe1cbb1caa282e3872a6089ee53532dc51a953ec9c521596017269f33573fda56a6d7def3f1f2607023af7bd940853bf91451995824db53f399303d0cbe2d90d79382fb7d729a68ff35bccc5da2df4642d58bdbc9c9e41b2d86c25784702d350f436ecfbf4b32ee44e882ff1333248b6f3bb5cd8cc9938f7bb1836a1319500236ef574921aacd1926742f3a578c06867abd0606dc5e3b2b3df637e883682be939edf17dbc5e6f8aa8a2bd6474f3b0354483e2b9799895fdd2780a388a8fea52a23b8e2c821dc0be061644edce76f245814199e9a78551abbf05c5a4328b93de4361e5ac5895777e023e1a72c4cf05bd04d3e4ac5a078d10c1303db210606ca54066db08eee3d08f202615077afc10216b2517a7a65b0c0847492679caa81cf0add0e30dd7e59f5dc7fafb80a01173f5a5f06cb79c4f4350bd07cfb465f458924c6c5d1fb0f6328960996f4583938e0b839f7571cf49e99b75b9c43f1fcafab9e53a40d5d51ed590e0bfb5446d3504d75d9a62cc4449f8d5d374ee466207c92354a8826a4d5e803d58637af5a31e3b786443b4891bce9585fc7211b385c84d17acced044a2dac75ac6f02ed227663fec929c380e1ef9cf7d60bc51e67ddbb686a9f29f980029f46fb463b0ef0b290eb98d0ec9147bc525842fee1b3922e3e973b7a8c9b533d485b4805e4bea3afd27267e4938fe571983bd75072c19c346027dd536f22d7ec5f191038b76174e8e0f65376b318ca01eaacb039d00357d0531820c964bbcb56f9fc9acf66182d693e59959c4edfcd31b6d1f4e3479ed2169affacbbd452cec0b22a46fe42b2f99b6c347b69c31711d39ba367626f0716cf7f026fb5cd1e0ac2a12af271917bed9b742a6158232dc1083e0e8e0b0d03c2d0d9788660da613959f82a1fe7485012e4189d592417866f970877919ed50058a91393b0d57b7f1ca3d5c232e5cc51d3d6aa83835c4b3bb703bdca1e40a2349ee86712fb041447076e43cf6199df6dc8ccd078fd19688d7788db2ef52b048c5739d87934325f939d4710d0acd1c81a588e9b834c06778a9dea8eee1d2832c62afaa0e6b3df117338186da092aff24f2878233c078f7c7a9baca060d9648a6a681bfa25df4625839eaa6c58822af20dd4813746b11eccfa773271dcd5d1f79928cb7c660dba4d6e5d68eb98dafe31c7b4649f84dd5541f5aa6d2511588708c9dedb9a42e420a5f13191283b9669a067424ae138272ffe1de1f831a38de142cf64449545bd238a4ec0046db45fbebf202bfd42b45d89ab0c9b06bc456f5809d9551c7f48b01c50f389399f6f971991dd2d3c285a0e6fa96f3659f0b316e993c3daf570a19dd840e8075930fcf6de3e2600c22a87d48f8cefb11f880dfa0b8d3f0a1b274b652e05ed515a9622550d172537ec7939fc45d802b2190c41b438f0a73e596b91b3b775ee8e7e670a7c91c7530284ee663aad6915221764c558d3b8317024e0fcee5916c93d2ab6e5cdab916392a81d772e5c6eb9ff73768301163562b38df39d653a40a5635e15c45ba345cf2ac07b149c2e180ab28b2d070f92106bd5ac7af26aec460ba8b78aca4165a9d0f23db630f4d149643b43c25b6ecc5a5b2907553cb6a623447 0 0 0)
def q126 : List Nat := eval% seedRows 256 0 v126 []
def v127 := (bytes 1612 0x5242517377568512d49965eedccbd4bf7324386f27ec6f24da66c389c6a15be7fddc7b726d0fc18c5d302c5eb7f1fc0737f1bd1119b6fadd745fe774021f7683273ebd24479aa8f096a2869e34214d0dd41f7a4ec8fce75b51db0fb505f45b1ddbf90dab00f751c8ca591d27018bfdcc28870f101c75c9002928cfb8bd3536f7301e2c6bdf18f7616fd90f683600bf27ee7d3ad4dbb5c83e2663ac253dc265afb3e4fc8262dfa8181ac2c732dcd4f4f71a01b820b256a54c6a437915e822f2a9539a3e7a97e9396116a4482c71521892258fa063936b9f3df2e7872c12c12788a1cd037da4473e0c568274f0dda4c434784984404f267c9532af224a4be7a46c68d1a306d53269b7bf80b33b00144eb7788332bc6d7b704e0ae21c7ad0105fb77eca868ff7131a64e87d9cb1803ed1f0d73473460d177ed97d217efd15ab7cb4d33a9b8981c8ffae9d058153b40adcd0a2195b8731d5f448a4fb5fb395ef8694f0780f7a8d23d9c228b4aa76c2e2929c56c9356ba8248626df6ce3821590db2cb7b9e1f6806147d734bf6dc0becc776fac4abb163bd793e190019fbcfb4763cf7f92ce3511efb8430b2eef20f7d0069ae4f0655cff88ff91d35eecf4b942114910637853bed1c652c08e71eae59a14d524fdbc610576510d87fdde0cd51020b1df8d5bde8be9d1e8be8e4e0f6185979d28bd7c739282dadd378086687fb86fd254bb2eab91ad5095b3e1fdbd22f9ff4146fd56d499d464f8b0a023934e1de03320551fbb9d732b04994e985aa25b88e92561e0c95653d3cfa527e84b2e13594ffcd401030962fed655836c0a0c4121c382938f2fb267d1f8332cffb915c18755a8a5a4b325ab6baff3e617e8d935dd2015bacf8c07b00b440416d8ae94b50dab8fb4965b9738fb695811081b8706ce2afe13a0cc73af4997b800c2d4457cd3233e033686b13f726568e2303a7f3da51da4c7cf9fd0ee39919a1d66ef550d6fed26b60ba34fc391eaae998972fc82e6cbeef2cb67c6edb50096772b1e2855dd155fb0879f0a2d09b95738fd9264c65d7385bc0de150caf039bd7e2aa1520ab9a492e3fefb3b60618c68f5d68b60d09055fd0d8539d85fe2138285f312d32fd5b8686f9944126d4883d7caf4ae6c343cb543b0ba4816ce034bf5ee997e0dd7dc10d305cb5515774e0c8d7c6fc4e8cd5d152e1fc930238f821f75aca0132dc806810bbef90d5de58dc09ebda617c25a71d4867897ba90d0ad62f39092e7be2545b05524f2090f429082711703976a4f556d86081676ca5a1f3d2a994ad4a41c7605209d110cf3352d0b7f7b7b160c278a2bf00dc151a948e72477d9623c581e17843de4f7653c2a7a9d73e3e56811f390c03225b471c3f11c87c8847eb68bd236a33768aafd5a87c1b067343ebed6d493202a53f67ef371b5c26dc8a428a655ef9cc2dcf9406b697d13cbad6d95662429ad553e978a375fc43d76daa283cedfea3c30a17eb4f441fe59726772d73825b3744cba4bd013b3ebbb9a75bfc6a6a70f35763771cc1c7934589dfecd30ca0ffd2637e9698972accb9052dfe86853945206c6eee6fd3aabd8320183e619d4e74599dff9603a37c849ed301510a721ea4cb9a9d70ce9b6fd963ac42794c7c3d56409782153ae628c86322b736e4ea50f6dc0d022c9e8d7b0f481a861c6b249603b81490f10045c80d7edf6b6aa84cc366b89c4d66ba3e00db59d21ba2927c576c5e8ef480b409c4d622e87709e11cecbc59747a0f0a1cda550576e9ef8dff584f24c55fd0ed6ad3c1334babd09f096ace45f2d3d956c2d53f6fcbeab8e7ee8364a6e777aa14928fc1c187c340a7595edceb0e99bf3e7b937fd4f50df19c79fe4165dc70859bbdebde9992ba3539c9dc63f17a1035147d44d0b57d4a7655792ac5229a869e31d46e021ca2125e3827dbbe8ed744e4b6f441c9b15defe0338ee6bb578ca0657b5f1b1d42bff1d22c39b8fe15af09623a5692711864fffce9603a853c83e7c23df17caf00ed8c1200ade89777ae8960be6c3b1bb166391108e941c102fd024ae3e546dd19af39b1102db6546450e9ab9b3fe7483c12b91b891fcb484a725899feab131853842c9c1741aec4e1b39efb5f3824e55052b6635ef6b320c 0 0 0)
def q127 : List Nat := eval% seedRows 256 0 v127 []
def v128 := (bytes 1718 0x1b36dc5233eb6bc112b70442e78236c8950dbec1250ecb4b974239687f3ddd9436de1fabf90077968c042ce74af7713b41f8a9a6f32c8b4b271d969d9f612378fde535eb8457dee95fbddf1b2bb0ffdbb7b17227ea8b85f04823b149d84e5a4eeb39ef02c5490dc0e4518e083034a353fc80bc294baf629f8e9c063ca1b6958e2e9f45cf85892e5836f928cedd61228406903a2705447a18fbfe498b35fbab2bc072ea0a99126e3b5e78ea5c0f7d4ebf6e59e7545a28803f6d983afb88a0153317b85414a762787cf87381c4465e961e4ec5851b10ccf0b9c753dd4f18a727cf6d303dd53f65762abbbdf869442ad9fa5299bd1bde5846202aca7e66d3b2eb0124000d472e78f8c9f6186b949df3679b4574f5fcb37ff08ab3bc43fc50af36f2d894b71e7d68723496e40d0a84d24107647b466b3a64903792744b88e01846cb2c45b6cdb2858ea45e47854dd4a832f8b355f86bbaa7625b79fa2624ade8cc7d94c5072ea258a789eb765c43062c80ddd8d8b0971b9654d03651f572a6ef1104f8b7657606bf4f265a251d1569db98bf1e3d17bcb88b0426778c01bff4a115fc6b67aec556813783c892b9c7c1ccee884754ad1ef969c897e6ccaef1c76c6c23cba550f25436fcf54ed4db00a193ae066872e2f23ebebf829a8d183b4ab66620c30e840c10000eda316beca98533c8760df4cf44c195e68bf2852659f9848f823698be5eb98f21c6f7763acd695076d0f66e3bd65d4b8059e87008195d51a37a839c59666fc1414df50c36488b0ecc621040b733a1a58f80326073df2d4cbbfaa8348285ef4005b7adca301f291a5cce11fa5128740f3f4f0dffc720f6ec427e249546d2d30d76f7b731bc916655b70ad1b2834cfe1778939cf3f4667026f34f6281a4f663d724a27deaab8af9c5c9328039404ec33070920f454cb9f153338c1e441792329380a86da6fbb327715f1a20cee2d1796d68fd25b559c6915a7503d0726a3d3a1fe772285fa6001626402ff6c2bcad9cd01822123822a96711bdd3fa2bcd50231b1d5d2c434cd65b11ab55b6b2dfcedeb0320f8af2f5dee56d8e1c4a6216d97b0e8ac47e3f2fbb5126be064355c1a227505c63d0e1bdfd894092c1f9c075f52b0eda52eb9b4acf149d9eae0cba3940d874c8226ebb640bd4ec47e9b28239960ae7f1683e7466de9f6eebb075b7b722102c913b15ebedfbf5229e7ca89bd7af6c64ef782f360cd251f37c14201568432f244cc37135a0f7a83a4a6a9f62a375eb57b9c91ef7cb684de8b1ec04b4166e6133b0af9cb4591074f0dfe79dbe2d186f81248098965a9d23b4a9a8d30c15c516fc6c5a0d852f28916703f32c2d2cb2c63803ae93c8558a9e76bf224e6b67a966548b7000fc68bab99633af9e2b1e47ee1ffc233fa1066a82ef27bea0acb89b187a2ef35e97c8d11fa7b02ea11a740010f3efb293281cfb47e38e8387a2db46e01cbced2cc1e92a0ec6fef7f223847b5753f72176f84bb87741b868089a9607870bfb02d742356c115fe7a03caf5f3011deee80b2a687c8f92dbd50d5f7c9990a9aec19429dbc8d0c10bb8748f1ed29d922e058c83d6c0a4c75d4312795e688abc79ff61897f8daedf2bcf0156d3ae2f8ef3cb26ef88a88d363b366b9d42f6dd78e2da7bfba38fe4202688a1838cc27497c9a23f5825b75e8472c2a1d4b01a94cecd9eb14b9e298b4b7c98ee964686edf3232db8488e58a444a4355b8243b37a5f83427a1fa6cb65919d862465242b4f10753c5bdf0f77e5929bfbd4606c5ecb657b724e9c1454a8921a1512021eb9fc854dd20d75d4f3956be760e926762a86baaff3401a44da506ce72df0d03ddb31452102f6d86eb5a49fef13cc777597109e389d68544052709000bceee14be879371b7cd094d60dd9a86c6af02773dc9a2dad3c7a3dff3ab8bc6dcdc30cfa522d8886528ca558d07ce90601cfca55ee8ea478212125274b343273628f03ec1cd4de5d1b083f524030a0d118933239db251f937f34c35c61e594d5339b007b025ed3ddfd549406115cbdbdcc7105af2eb9603aceb059dbbc34bcdac096706b879c78c11c12f5af206e54c21c62af2014fd2247e2a1b0f00fe5d6c03dbfa4e12a1eb09cdf95d533dd414acf0878793644b2c8739605cd7d83e98693666944a4dd07b00b1ac35153995bbdadff404502159ba6fb2e0570bc4675e10bc98c3d0f1ff3ff34fd3dea7fb9dd9db97ecdf590f5c9099803dd168086c3e4f2bbd39ed7d1830abdd4296e1d9 0 0 0)
def q128 : List Nat := eval% seedRows 256 0 v128 []
def v129 := (bytes 1805 0x5909f90e57c9713de2454083e7d1c4f4ffa953bbfc8ddcd49f8f41aafb701f3e034237201b078a58aef0bc143f6cf605f525fabcf216bae06b81bba574fc9300c23d2ca2ce6ef916ddcf1076f880390e57dee5fbe325da4a374b639630e00e0d6629f02a2f38bca4bcc6f846aaea6171f2f145960bc779d73fbcd0be4b048cd27dce6833569db73b20517b77bb70b0b17b73892983614ebe2b502b7b98301161c8c90014d5a610ff4a3834987ccbd1c02289f2e5bb915a322f3572a30f0fcf83f7d406293a292973b0dc8ecd33b653733ef489939794225509b1a71ec81014392b5957292731a7b5a651d2195869087b13e4541c889f17418773805ce10d72d2de9c44b579546e2240d31279dca53577f2692db1675db046ca89e59b7846a62ccca249fb0ab2911ad2951391c6263fc8fc7f04bb202e5312801732fa1268f44dae5ef84adc2a82dffb06e5c14f64f78c72a5a666e87685f3e0c667237fb96d7bab46a6474eb69aa3eba054f41c85cd885eff9112ae0b629324437a28aae87f553da17f81d769d1e6387ef037c51fe1ec0bd419f431c6d7afed2f9d236ecb81c08f202783d96b419a36db14c29479c40eb7b4c0a4ff939069d13ecdfa92444883067b8c9d5634b5855dab9ce6ed95cbae4736fc7509ef7f9461906b25555892ecce3d85fcc4e112e3952daacf976e1721a250cd100d3396048f548b466676e175022c5c5669c9991163818ea442a2dd20cadf2d7cb7da77c2f0e2e472d8b63bd427729aa8b035ccf8d094f9628dd33a23bba89627751c2940b4b7914a2b45b591a9fb19fe96a30803eedba0bb5e2a810e424728034ccf8a2440cca51b27c8a0df35b5d7cd8278597ee52ae3a4543396af1050b2ca8400c2881b4dcd237ebbe7e9b625df7afca6ea57cc2d8ea4b755c7eb8b1ffc3bc9e32553a6109ffee71c2ae7caa1d6f9633de87a31dc011abc128f7ceb1db633f82055215dd6ea455e8d0a21233386699bee5ec93e22849b162ec0fb024aa6454b03865002878cd79356037d2d6f85a63162960b03ac342724403e77e65cb17f5c4ba7ebbb7cd8b7d13afb97dcd20d649e850ed97a5fc8f2e99fbd0e5ad39280097782e8f79a2139023e6709e0d20a6b43067f1ad076799a2d254a785e6469518cff8a24e37ce75a119c53354c0fd4377397a02ef5c3c0074b97a9a6db189e0102b5bda31aa2954967731d8eb9e95173c15b83b7aaad0d880af5ceb94688263e862093df22a86f934f8bd551ed532ee61e5b27a15c61c339ded558e0f265f6a201345a58ce3abdd02c10b580d963526fe34bef0f4c4d7c66847f8b12077a7af9449f23d05429c514ad29503f3160391f25ab10c32706f90209e15da64cba5c7b53ddd136feb063d4b137d6c286f65106f9cb04b18ff8468fef8c8b07fbbbb36ae514f12151d34b5b37afc84514acec897c59740497752fcdefeeb509559d8509f042dbf9bc2827da2cbe07c8c2f5f7f40bf93dd8035020e11b9b8019b099d63b8fd6561ef73bcf7f88b19131f6210942a20b9c4b3f97593537c445046304a4e94f177ade34ad781127eb1bdc41d0ad8a072dde15bf01265828a4222895e29444b7c274c9f74dd8582667e43aa10608d758a7c86d0a36c8b7a5cdb9ae9f8cf1e40dde6b9e54e9d885359913cb8856540b1737844d414181af91d38bd90ff2c7c1d2adf8c7ec6340bcfdf0e838b6c67e857762327cfc786411ad418b37ff2d4e49046789f2a2f6d17db198f6066a5f9682d03e42b983bf924e36a993040b358b24a169192f75f8972f5a3611a4992a981b04298f0c261ebc768cbdf017fa075b5c0f96e2fa50355eeefadcd1a2775b11c475ba9e3179fc15f93b40854c15ce25a39a50da84241aaa2fdedc5dd5b40cdea1845487e4b1cdea1553c8f4fa06b5a195288f6dcc048b93e5ef7ceb373dd4b1eefccfc5e3cebc79edd4c0086f9e6911e1752e40a2f5671d12438ff54995e12b0fdef3c56dd967c48d8ce1ffd33d3fedb309d0fb23d400575ab6b5f1269f4702a5a1998be40ced461c81bc8a2becf565cc8eddf549726bbb7f32f5368766df40448e025bb6b1cbce97ffafaa663f27e82abf493a68eb6a6fc3f17ac3f51b124851fd5cf594fdf28562096a864e9cbf725d17d2bb89211b3b9341c53078cfc26211b84d62d0dfeb7318ad7525ef28c664c7e975bc3ad5e3df89fb8557f87e2d489c4d35a80288205d8151c2fe8a06920e4713704044b8f06b945207c37833ab4a93606e9552f92b945d5e2c4eac15269a71e1b96217611b88795c9fbe8b851f3173a3ac3050e2575a85d995138bd15c5f9f245a890b39fc4809cf1b558764eaf7f51f1b644d49a9cf84c67f7056df5e87ced6b214fbf4bec3b2d327ed201350fad63f8fb2610acde268f422 0 0 0)
def q129 : List Nat := eval% seedRows 256 0 v129 []
def v130 := (bytes 2077 0x498ad80ee0f76c539678575281d49ce433fe2e1b1f4a550a88e886292a19d6ed40607f0fa5876853f2ff48d9cfbd42482047af581a95e3b48eca9141c9e2025fa4ebfd7ea347aa90a3d76ed7a0a360a5ac15814ad068d32c68b7e062c350bb1a3de10ffaf4a458cb0de8c7de460fd0f71673b68ba43e505891d5557aa36d724c1b7b8334abe4f1c1054fe3432c5c9b035e2b882aea15afc13e4ea853db45cf86a1e32f8df276fbff104064e2d7f820bbb694391e8545980fa5fc59ae53d7acea4af8a2a308dee8ee9ba5e95edfcc2ce36f243ba678d9236734688f84a488dca95b78ddd3c4d19749e6d36b847fd7f381b831da00616a83bde3cfd78edbf8e2d832cd63bff5017e16eaa58eb1e99116ac6dc95202cf580979b28f6724c9dd5140e427e07ba562bd19d73968c92854568292a200123aceef287f66acaea2889e0393fe36789e9f25836169228b21627620984092b856ab581aabc82b1ea5b97fb76e560f094b38231ccc43b527cbda2d92b04faec3c48ab56cc504ffebb55004e1928c7463da2e398d0b95078237e77bdabe48547e82d580e508bce28bd3072785b12a4aca1e10ff13f05aa4f6dbc3d3d5a08ad3d1f64936f83dc8169fa7a3ae83a6487f6dfe010c2f1d7bbf5bb0fe1a7fd19d920d27c2ac7034cde133a867ebc6d98d315a990b98a99f9248aada290b114a80ead9548d925c221e3a3ca298b2557e12d08224722fa9ccfa1db6fcf99b9428ee42d9b89a6276cff6e7639818cee19a10c59e8ba29c4aa69bd6b40ed857ed768575c11a55cfb8b26986bc22a98224c595b4af893959d00379dea53b7beb8128cecdd014accb7e693fd35b434c1b44bd59fe2fe6e8c4160f4f84ffedbcd4668643f46262ee701d7314172143080b0ef18f5d208abac1268d6faeca76e02120a689d56c5e9214d5260186ba95a9aa6ff9595b23af098402bf42ddb84022ab230d647f749902b9757019a717c1ad88bef0fe301e95fac7699db620448d6190f04907f97fa4e96cd7b039812185ad038be8f42db4ef3a43a8f54d6dea0977cf6095691c77d8430502ad2daf8cce17be99912b79609b2678ef884a1e9aae7ebbab3cb0b3f500267b9314c5bdf8d10d84cc29e4f4a44a66e984c0ac2acb48e8373e1087b1bdeddfc3aeb9b7de0a5522380aa5bbe6b93daae0023727b8f1847a91e252fa31913b0ae7c09db04c8f88f727d2e1b7300c79ab79dab16ab9ccf42a1ab963e0460eeabd8ec0e6b9ebf5ad6702401355b4847cb6f73da68af327030aab74427cdd19b6f666f334fbfb608e0a552ed207c0a30d2e3eeb621506f7c5600bc6a6fe082cf7136e86910926fd37ace0033342dcde5d6bd3ea25f5b4118ef7e73cc04a872d7ea4c156db3dfaa910b68becba905a0d48b585f43b13fd022714f70c260519749afcb7b7b567417e3332f9186aecfbf3970e1d937b8b74b9b9a57f5e19d7247904624076a87164e76dcf5567ab86c30bfe4909ddc7e93377da8823ecd6e82379f33c8e0db93e79fd98f935099bf441577ad1568dea173d3f54a65e808a1ea509d5219665fdf699e4cc971c78593762f35d45c254380c9de2734af4451b31d20c4816eb2066d3b16a66c7f4b5f294468866053e923273408bc1a39eec0f58bacbabce9ac97b2d127d3c774ea77a712ab601ee76a044658f2daf42e7121c0109a4002986893ac83d846d59bddb123aacde326cebe35d23444be0909488f4692a5c678d943f702c758e7284d24f97101def2b16b28d1148b1e7488215e233a942bb383a0b1538a94b5d07bbd6ea4dce4abb9818394c26a667ad7d5d36e9d27d5ddf25c92e087e66da090f556bfa39e3f4af4a86a262821c0da8565550db8ce3d4ec4600c2efef676710b12839d7bc7c8d5e44a4e3a240b61ba94da40a4d23e9da1ff912d5708e89b2de2f08c51bae0310753b410656af5ecc628a7e1f753550845dc394cd21ed96cec8071d05fe530c9aefc2129968c2609e257c282bd63ad2102a8250b9509eea748ccbdfe59506791751bc58e5600398abe90a0d31d980db6b56e46819319d1c628472321198a153b52094e05c622883124cc2c684616b565554f600f0501a05f48fcfbdc628c9bf17ac39c72c97332299cb44fc3695f69d63b90ba4f19b05d67ed399815ce1c21e56e13d9e88c05ac59ad2cbbc4edc9d3879e13f5a080dcdefcff3aaf9ba9c2955cd97ebc2c0628c13317a0ea926622965ae05ecf04d6ae15186fb7f1e4187c88334d4f66fb3ab9d861a45bafde99348d68e567a1e8a6da5258e9c11971a06e7a577fb8d6b0c6bd482b4e199995e9e6f3706ea1fb98297205b96ecde85d6a0cbe2fc70f6f6641ecb308bedb95f298ac8882aba8969d942264de2e627a81268ae0f09eb438f5743896d9b02b5dc2572d67b0bc868cf6825c7f5d57d776b92024bcd46414c80b470213355cf275cf4d025dbcf29b8f13cda00ce2775ac9f06323deaa36b56595f4d7dea0c045d27029fabf372fa363e0c1e44c3083999cbf40c3977f758f44d13db0c17f8f8910e58680d306c1ef9a3dc2f26decb1473282862b7fb14b55e9e831a9ae5a77addc984bbec125dd3db7c8441035f7825273470afdbb058166902311a10488fdb8179139eade3ea9e2c6d6e950e3ca70db849b2330d0eaa7d1c30d113fe4a972d566e0de0394a14c517b35a7555e5b460b11b34b735d885e59b8ea75b1cdfe7653e86ef70d381847df0cfb7d7ebb90f194f6dd55a59cdf2e 0 0 0)
def q130 : List Nat := eval% seedRows 256 0 v130 []
def v131 := (bytes 30 0x1e4fa0ef2c8e7159c2de1660abc22a4e7e26517db72b96fa9aad6c6e433 0 0 0)
def q131 : List Nat := eval% seedRows 3 0 v131 []
def ps : Array Nat := ([q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34,q35,q36,q37,q38,q39,q40,q41,q42,q43,q44,q45,q46,q47,q48,q49,q50,q51,q52,q53,q54,q55,q56,q57,q58,q59,q60,q61,q62,q63,q64,q65,q66,q67,q68,q69,q70,q71,q72,q73,q74,q75,q76,q77,q78,q79,q80,q81,q82,q83,q84,q85,q86,q87,q88,q89,q90,q91,q92,q93,q94,q95,q96,q97,q98,q99,q100,q101,q102,q103,q104,q105,q106,q107,q108,q109,q110,q111,q112,q113,q114,q115,q116,q117,q118,q119,q120,q121,q122,q123,q124,q125,q126,q127,q128,q129,q130,q131].flatten.mergeSort (· ≤ ·)).toArray
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j0 : JumpBook.Page := ⟨eval% tree ps 10 0 256,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j1 : JumpBook.Page := ⟨eval% tree ps 10 256 512,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j2 : JumpBook.Page := ⟨eval% tree ps 10 512 768,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j3 : JumpBook.Page := ⟨eval% tree ps 10 768 1024,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j4 : JumpBook.Page := ⟨eval% tree ps 10 1024 1280,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j5 : JumpBook.Page := ⟨eval% tree ps 10 1280 1536,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j6 : JumpBook.Page := ⟨eval% tree ps 10 1536 1792,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j7 : JumpBook.Page := ⟨eval% tree ps 10 1792 2048,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j8 : JumpBook.Page := ⟨eval% tree ps 10 2048 2304,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j9 : JumpBook.Page := ⟨eval% tree ps 10 2304 2560,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j10 : JumpBook.Page := ⟨eval% tree ps 10 2560 2816,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j11 : JumpBook.Page := ⟨eval% tree ps 10 2816 3072,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j12 : JumpBook.Page := ⟨eval% tree ps 10 3072 3328,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j13 : JumpBook.Page := ⟨eval% tree ps 10 3328 3584,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j14 : JumpBook.Page := ⟨eval% tree ps 10 3584 3840,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j15 : JumpBook.Page := ⟨eval% tree ps 10 3840 4096,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j16 : JumpBook.Page := ⟨eval% tree ps 10 4096 4352,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j17 : JumpBook.Page := ⟨eval% tree ps 10 4352 4608,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j18 : JumpBook.Page := ⟨eval% tree ps 10 4608 4864,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j19 : JumpBook.Page := ⟨eval% tree ps 10 4864 5120,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j20 : JumpBook.Page := ⟨eval% tree ps 10 5120 5376,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j21 : JumpBook.Page := ⟨eval% tree ps 10 5376 5632,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j22 : JumpBook.Page := ⟨eval% tree ps 10 5632 5888,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j23 : JumpBook.Page := ⟨eval% tree ps 10 5888 6144,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j24 : JumpBook.Page := ⟨eval% tree ps 10 6144 6400,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j25 : JumpBook.Page := ⟨eval% tree ps 10 6400 6656,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j26 : JumpBook.Page := ⟨eval% tree ps 10 6656 6912,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j27 : JumpBook.Page := ⟨eval% tree ps 10 6912 7168,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j28 : JumpBook.Page := ⟨eval% tree ps 10 7168 7424,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j29 : JumpBook.Page := ⟨eval% tree ps 10 7424 7680,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j30 : JumpBook.Page := ⟨eval% tree ps 10 7680 7936,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j31 : JumpBook.Page := ⟨eval% tree ps 10 7936 8192,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j32 : JumpBook.Page := ⟨eval% tree ps 10 8192 8448,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j33 : JumpBook.Page := ⟨eval% tree ps 10 8448 8704,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j34 : JumpBook.Page := ⟨eval% tree ps 10 8704 8960,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j35 : JumpBook.Page := ⟨eval% tree ps 10 8960 9216,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j36 : JumpBook.Page := ⟨eval% tree ps 10 9216 9472,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j37 : JumpBook.Page := ⟨eval% tree ps 10 9472 9728,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j38 : JumpBook.Page := ⟨eval% tree ps 10 9728 9984,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j39 : JumpBook.Page := ⟨eval% tree ps 10 9984 10240,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j40 : JumpBook.Page := ⟨eval% tree ps 10 10240 10496,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j41 : JumpBook.Page := ⟨eval% tree ps 10 10496 10752,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j42 : JumpBook.Page := ⟨eval% tree ps 10 10752 11008,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j43 : JumpBook.Page := ⟨eval% tree ps 10 11008 11264,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j44 : JumpBook.Page := ⟨eval% tree ps 10 11264 11520,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j45 : JumpBook.Page := ⟨eval% tree ps 10 11520 11776,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j46 : JumpBook.Page := ⟨eval% tree ps 10 11776 12032,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j47 : JumpBook.Page := ⟨eval% tree ps 10 12032 12288,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j48 : JumpBook.Page := ⟨eval% tree ps 10 12288 12544,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j49 : JumpBook.Page := ⟨eval% tree ps 10 12544 12800,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j50 : JumpBook.Page := ⟨eval% tree ps 10 12800 13056,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j51 : JumpBook.Page := ⟨eval% tree ps 10 13056 13312,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j52 : JumpBook.Page := ⟨eval% tree ps 10 13312 13563,by decide +kernel⟩
def jumps : JumpBook.Index := (.fork 109455477631 (.fork 2344326373 (.fork 93211903 (.fork 8057611 (.fork 275207 (.leaf j0) (.fork 1988197 (.leaf j1) (.leaf j2))) (.fork 20250367 (.leaf j3) (.fork 47800567 (.leaf j4) (.leaf j5)))) (.fork 471597733 (.fork 160536127 (.leaf j6) (.fork 290258431 (.leaf j7) (.leaf j8))) (.fork 1162107871 (.fork 761330963 (.leaf j9) (.leaf j10)) (.fork 1630288927 (.leaf j11) (.leaf j12))))) (.fork 13931018911 (.fork 6058521463 (.fork 3191865343 (.leaf j13) (.fork 4507476223 (.leaf j14) (.leaf j15))) (.fork 8169058591 (.leaf j16) (.fork 10342090567 (.leaf j17) (.leaf j18)))) (.fork 34229001721 (.fork 19564468831 (.leaf j19) (.fork 25682651143 (.leaf j20) (.leaf j21))) (.fork 60560411143 (.fork 45793478641 (.leaf j22) (.leaf j23)) (.fork 81366221311 (.leaf j24) (.leaf j25)))))) (.fork 3500322848767 (.fork 528510108421 (.fork 257917839763 (.fork 154263977983 (.leaf j26) (.fork 201595027327 (.leaf j27) (.leaf j28))) (.fork 326921993407 (.leaf j29) (.fork 422268580273 (.leaf j30) (.leaf j31)))) (.fork 1200296820223 (.fork 698117322493 (.leaf j32) (.fork 883548116767 (.leaf j33) (.leaf j34))) (.fork 2084733943807 (.fork 1599894126463 (.leaf j35) (.leaf j36)) (.fork 2620730358271 (.leaf j37) (.leaf j38))))) (.fork 46909492305937 (.fork 9657904529407 (.fork 4940656897951 (.leaf j39) (.fork 6745457752063 (.leaf j40) (.leaf j41))) (.fork 20552969164927 (.fork 13386714295711 (.leaf j42) (.leaf j43)) (.fork 28587076550653 (.leaf j44) (.leaf j45)))) (.fork 248024892539653 (.fork 77115608827903 (.leaf j46) (.fork 133841922554887 (.leaf j47) (.leaf j48))) (.fork 1666312423480591 (.fork 554789515526143 (.leaf j49) (.leaf j50)) (.fork 7791184772562943 (.leaf j51) (.leaf j52)))))))
end Seed
def jump (p : ℕ) := Seed.jumps.get p
def hitPrime (z : ℕ) := z/32
def hitJump (z : ℕ) := z%32+1

def RowData.valid (r : RowData) : Bool :=
  verifyRow (r.hits.map hitPrime) r.k (2*r.w) r.cert &&
    r.hits.all (fun z => hitJump z == jump (hitPrime z))

theorem next_dyadic {R : Finset ℕ} {O F : List ℕ} {N t p i d : ℕ}
    (s : Feasible R O N (3*O.prod) (2^t)) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F.reverse) (p+1) (3*(p::F.reverse).prod) (2^(t+((p+1)/d).log2)) := by
  have x := next_state s hp least hf eq
  have dd : 0 < d := by
    by_contra! h
    have hz : d=0 := by omega
    simp [hz] at eq
  have eqi : ((p+1)/d).log2 = i := by rw [eq,Nat.mul_div_cancel _ dd, Nat.log2_two_pow]
  rw [eqi]
  have perm : (p::F).Perm (p::F.reverse) := List.Perm.cons p (List.reverse_perm F).symm
  have prodEq := perm.prod_eq
  have scaleA : 3*O.prod*p = d*(3*(p::F.reverse).prod) := by
    rw [←prodEq,(split_resources hf).2,List.prod_cons]; ring
  have scaleB : 2^t*(p+1)=d*2^(t+i) := by rw [eq,pow_add]; ring
  refine ⟨x.primes,fun q h => x.reserves q (perm.mem_iff.mpr h), perm.nodup_iff.mp x.distinct,
    fun q h => x.free q (perm.mem_iff.mpr h),x.absent,x.floor,?_,?_,?_⟩
  · simpa only [←prodEq] using x.ledger
  · have h := x.below
    rw [scaleA,scaleB,mul_assoc,mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have h := x.near
    rw [scaleA,scaleB] at h
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dd
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h

def Dead (N t : ℕ) (O : List ℕ) : Prop := ∀ R : Finset ℕ, ¬ Feasible R O N (3*O.prod) (2^t)

theorem shape_no_internal {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (no : ∀ q ∈ R, ¬ q ∣ p+1) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    exact no q hq hdvd)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

theorem weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem jump_pos (p : ℕ) : 1 ≤ jump p := (Seed.jumps.safe p).1
theorem jump_excludes (p j : ℕ) (hj : 1 ≤ j) (lt : j < jump p) : ¬ (2*j*p-1).Prime :=
  (Seed.jumps.safe p).2 j hj lt

theorem edge_floor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (rgt : 3<r) (qgt : 3<q)
    (hd : r ∣ q+1) : 2*jump r*r-1 ≤ q := by
  obtain ⟨m,hm⟩ := hd
  have evenQ : 2 ∣ q+1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have oddR : ¬2 ∣ r := by rcases hr.eq_two_or_odd with h|h <;> omega
  obtain ⟨j,hj⟩ := (Nat.prime_two.dvd_mul.mp (hm ▸ evenQ)).resolve_left oddR
  have eq : q+1=2*j*r := by rw [hm,hj]; ring
  have pos : 1 ≤ j := by
    by_contra! h
    obtain rfl : j=0 := by omega
    simp at eq
  have bound : jump r ≤ j := by
    by_contra! hjump
    exact jump_excludes r j pos hjump ((show 2*j*r-1=q by omega).symm ▸ hq)
  have scaled := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 bound)
  omega

def chainWeight (p : ℕ) : ℚ := (1+1/(p:ℚ))*weight (2*jump p*p-1)

theorem jump_floor {p : ℕ} (hp : 2 ≤ p) : 2*p-1 ≤ 2*jump p*p-1 := by
  have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (jump_pos p))
  omega

theorem chain_le {p : ℕ} (hp : 2 ≤ p) : chainWeight p ≤ weight p := by
  have hf := jump_floor hp
  have floor : 2 ≤ 2*p-1 := by omega
  have hw := B_anti floor hf
  have nn : (0:ℚ) ≤ 1+1/(p:ℚ) := by positivity
  have pos : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold chainWeight
  calc
    _ ≤ (1+1/(p:ℚ))*weight (2*p-1) := mul_le_mul_of_nonneg_left hw nn
    _ = weight p := by
      unfold weight
      push_cast [Nat.cast_sub (by omega : 1≤2*p)]
      have u : (p:ℚ) ≠ 0 := by linarith
      have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
        apply (eq_div_iff u).2
        rw [add_mul,one_mul,div_mul_cancel₀ _ u]
      rw [frac,div_mul_div_comm]
      apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
      ring

theorem chain_base {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ chainWeight p := by
  have h := jump_floor hp
  have w := weight_one (show 2 ≤ 2*jump p*p-1 by omega)
  exact le_mul_of_one_le_right (by positivity) w

theorem chain_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (chain_base hp)

theorem chain_step {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (qgt : 3<q)
    (pgt : 3<p) (hd : q ∣ p+1) : (1+1/(q:ℚ))*chainWeight p ≤ chainWeight q := by
  have lo := edge_floor hq hp qgt pgt hd
  have elementary := jump_floor hq.two_le
  exact mul_le_mul_of_nonneg_left ((chain_le hp.two_le).trans (B_anti (by omega) lo)) (by positivity)

theorem chain_ratio {p : ℕ} (hp : 2 ≤ p) :
    chainWeight p = ((jump p * (p+1) : ℕ) : ℚ) / ((jump p*p-1 : ℕ) : ℚ) := by
  have j := jump_pos p
  have jp : 2 ≤ jump p*p := (Nat.le_mul_of_pos_left p j).trans' hp
  have hh : (2:ℚ) ≤ p := by exact_mod_cast hp
  have jj : (1:ℚ) ≤ jump p := by exact_mod_cast j
  have hhj : (2:ℚ) ≤ (jump p:ℚ)*p := by exact_mod_cast jp
  unfold chainWeight weight
  rw [Nat.mul_assoc 2 (jump p) p]
  push_cast [Nat.cast_sub (by omega : 1≤2*(jump p*p)),Nat.cast_sub (by omega : 1≤jump p*p)]
  have u : (p:ℚ) ≠ 0 := by linarith
  have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
    apply (eq_div_iff u).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ u]
  rw [frac,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
  ring

theorem roots_bound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (C : Finset ℕ)
    (cp : ∀ p ∈ C, 2 ≤ p)
    (cover : ∀ p ∈ R, p < H → (∀ q ∈ R, ¬q ∣ p+1) → p ∈ C) :
    ∏ q ∈ R, (1+1/(q:ℚ)) ≤
      (∏ q ∈ C, chainWeight q) * (weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3))) := by
  classical
  let F := O.toFinset
  have ids : (∏ q ∈ F,q) = O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  obtain ⟨a,hled⟩ := s.ledger
  rw [←ids] at hled
  have pr (p : ℕ) (hp : p ∈ R) := (s.primes p hp).1
  have ps : ∀ q ∈ R ∪ F, q.Prime := fun q hq =>
    (Finset.mem_union.mp hq).elim (pr q) (fun h => s.reserves q (List.mem_toFinset.mp h))
  have sep : Disjoint R F := Finset.disjoint_left.mpr (fun q hR hF => s.free q (List.mem_toFinset.mp hF) hR)
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := factorBudget ps sep hled hr h2
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
    have b := budget r hr h2
    exact ⟨by by_contra h; rw [if_neg h] at b; omega,
      two_mul_le hr h2 (pr p hp) (by have := (s.primes p hp).2; omega) hd⟩
  have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2)
      (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
    by_contra ne
    have dp := demand hd hr
    have dq := demand he hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget r hr h2
    rw [if_pos (info hp hr h2 hd).1] at b
    omega
  obtain ⟨g,hg⟩ := exists_child F
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have inc {p : ℕ} (hp : p ∈ R) (h : g p ∈ R) : 2*g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
    exact (info hp hr h2 (hg p).1).2
  have paths := path_bound g chainWeight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have := inc hp h; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => by
      obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
      exact unique hp hq hr h2 (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => chain_base (pr p hp).two_le)
    (fun p hp h => chain_step (pr _ h) (pr p hp) (s.primes _ h).2 (s.primes p hp).2 (hg p).1)
  let T := R.filter (fun p => g p ∉ R)
  have term {p : ℕ} (hp : p ∈ T) : ∀ q ∈ R, ¬q ∣ p+1 := by
    obtain ⟨hR,hn⟩ := Finset.mem_filter.mp hp
    have eq : g p = 1 := by
      by_contra h
      obtain ⟨hr,h2,notF⟩ := (hg p).2.2.1 h
      exact notF ((Finset.mem_union.mp (info hR hr h2 (hg p).1).1).resolve_left hn)
    intro q hq hd
    exact s.free q (List.mem_toFinset.mp ((hg p).2.1 eq q (pr q hq) (by have := (s.primes q hq).2; omega) hd)) hq
  let small := T.filter (fun p => p < H)
  let big := T.filter (fun p => ¬p < H)
  have bigR {p : ℕ} (hp : p ∈ big) : p ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have bigH {p : ℕ} (hp : p ∈ big) : H ≤ p := Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have sm : small ⊆ C := fun p hp => cover p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    (Finset.mem_filter.mp hp).2 (term (Finset.mem_filter.mp hp).1)
  have sml : ∏ p ∈ small, chainWeight p ≤ ∏ p ∈ C, chainWeight p := by
    apply Finset.prod_le_prod_of_subset_of_one_le sm
    · intro p hp; exact zero_le_one.trans (chain_one (cp p (sm hp)))
    · intro p hp _; exact chain_one (cp p hp)
  obtain ⟨f,hf⟩ := exists_child ∅
  let V := big.filter (fun p => f p ≠ 1)
  let M := big.filter (fun p => ¬f p ≠ 1)
  have cV : V.card ≤ F.card := Finset.card_le_card_of_injOn f (by
    intro p hp
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 hne
    exact (Finset.mem_union.mp (info (bigR hb) hr h2 (hf p).1).1).resolve_left
      (fun hR => term (Finset.mem_filter.mp hb).1 _ hR (hf p).1)) (by
    intro p hp q hq eq
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 (Finset.mem_filter.mp hp).2
    exact unique (bigR (Finset.mem_filter.mp hp).1) (bigR (Finset.mem_filter.mp hq).1)
      hr h2 (hf p).1 (eq ▸ (hf q).1))
  have hV : ∏ p ∈ V, weight p ≤ weight H ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (bigH (Finset.mem_filter.mp hp).1)
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hf q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((H:ℚ)+1)/((H:ℚ)-3) := by
    apply tail_bound _ _ H rfl (by omega) (fun q h => bigH (Finset.mem_filter.mp h).1)
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one := weight_one (show 2 ≤ H by omega)
  have nnM : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos)
  have nnB : 0 ≤ ∏ p ∈ big, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR hp)).pos)
  have cV' : V.card ≤ O.length := cV.trans_eq (List.toFinset_card_of_nodup s.distinct)
  have bigBound : ∏ p ∈ big, weight p ≤ weight H^O.length * (((H:ℚ)+1)/((H:ℚ)-3)) := by
    rw [←Finset.prod_filter_mul_prod_filter_not big (fun p => f p ≠ 1) weight]
    exact mul_le_mul (hV.trans (pow_le_pow_right₀ one cV')) hM nnM (pow_nonneg (zero_le_one.trans one) _)
  have partialBig : (∏ p ∈ big, chainWeight p) ≤ ∏ p ∈ big, weight p :=
    Finset.prod_le_prod (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le))
      (fun p hp => chain_le (pr p (bigR hp)).two_le)
  calc
    _ ≤ ∏ p ∈ T, chainWeight p := paths
    _ = (∏ p ∈ small, chainWeight p) * ∏ p ∈ big, chainWeight p :=
      (Finset.prod_filter_mul_prod_filter_not T (fun p => p < H) chainWeight).symm
    _ ≤ _ := mul_le_mul sml (partialBig.trans bigBound)
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le)))
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (cp p hp))))
structure Entry where
  p : ℕ
  w : ℕ
  kept : List ℕ
  j : ℕ

def entries (r : RowData) (w L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  if r.w == w && decide (H < 2^(r.k+1)*w) then
    some (((r.hits.filter (fun z => let p := hitPrime z; decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)))).map
      (fun z => ⟨hitPrime z,w,kept,hitJump z⟩)))
  else none

def gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List Entry)
  | [],d,kept => f d kept
  | c::cs,d,kept => do
    let left ← gather f H cs d (c::kept)
    if H < 2*(c*d) then return left
    let right ← gather f H cs (c*d) kept
    return left ++ right

def collect (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gather (fun w kept => entries (pool w) w L H kept) H O 1 []

theorem weight_list (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (∏ q ∈ qs.toFinset, chainWeight q) ≤ (qs.map chainWeight).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := chain_one (ok q (by simp))
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    have pos : 0 ≤ (qs.map chainWeight).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact zero_le_one.trans (chain_one (ok x (List.mem_cons_of_mem q hx))))
    by_cases present : q ∈ qs.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem present,List.map_cons,List.prod_cons]
      exact rest.trans (le_mul_of_one_le_left pos hq)
    · simp only [List.toFinset_cons, Finset.prod_insert present,List.map_cons,List.prod_cons]
      exact mul_le_mul_of_nonneg_left rest (zero_le_one.trans hq)

theorem weight_quotient (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (qs.map chainWeight).prod =
      (((qs.map (fun q => jump q*(q+1))).prod : ℕ) : ℚ) / (((qs.map (fun q => jump q*q-1)).prod : ℕ) : ℚ) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hp := ok q (by simp)
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    simp only [List.map_cons,List.prod_cons,rest,chain_ratio hp,Nat.cast_mul]
    rw [div_mul_div_comm]

theorem reach_numbers {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    (2^256*A*(H-1)^O.length*(H-3))*(qs.map (fun q => jump q*q-1)).prod ≤
    ((2^256+1)*B*(H+1)^(O.length+1))*(qs.map (fun q => jump q*(q+1))).prod := by
  classical
  have rtail := roots_bound s high qs.toFinset (fun q hq => cp q (List.mem_toFinset.mp hq))
    (fun q hq hh hn => List.mem_toFinset.mpr (cover q hq hh hn))
  have hH : (5:ℚ) ≤ H := by exact_mod_cast high
  have nonneg : 0 ≤ weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3)) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one (by omega))) _) (div_nonneg (by linarith) (by linarith))
  have tail := rtail.trans (mul_le_mul_of_nonneg_right (weight_list qs cp) nonneg)
  have product (q : ℕ) (hq : q ∈ R) : (1+1/(q:ℚ))*q=(q:ℚ)+1 := by
    have : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have prodR : (∏ q ∈ R,(1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [←Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have posR : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←prodR] at near
  have near' : 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ posR
    norm_num [mul_assoc] at near ⊢
    exact near
  have total := near'.trans (mul_le_mul_of_nonneg_left tail (by positivity))
  have dp : 0 < (qs.map (fun q => jump q*q-1)).prod := List.prod_pos (fun z hz => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have hpos := (Nat.le_mul_of_pos_left x (jump_pos x)).trans' (cp x hx)
    omega)
  let num := (qs.map (fun q => jump q*(q+1))).prod
  let den := (qs.map (fun q => jump q*q-1)).prod
  have dpos : (0:ℚ) < den := by exact_mod_cast dp
  have h1 : (0:ℚ) < (H:ℚ)-1 := by linarith
  have h3 : (0:ℚ) < (H:ℚ)-3 := by linarith
  rw [weight_quotient qs cp] at total
  change 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*((num:ℚ)/den*(weight H^O.length*(((H:ℚ)+1)/((H:ℚ)-3)))) at total
  unfold weight at total
  rw [div_pow] at total
  field_simp [ne_of_gt dpos,ne_of_gt h1,ne_of_gt h3] at total
  change 2^256*A*(H-1)^O.length*(H-3)*den ≤ (2^256+1)*B*(H+1)^(O.length+1)*num
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast [Nat.cast_sub (by omega : 1 ≤ H),Nat.cast_sub (by omega : 3 ≤ H)]
  rw [pow_succ ((H:ℚ)+1)]
  linarith only [total]
def descending (a b : Entry) : Prop := b.p ≤ a.p
instance : DecidableRel descending := fun a b => Nat.decLe b.p a.p
instance : Std.Total descending := ⟨fun a b => Nat.le_total b.p a.p⟩
instance : IsTrans Entry descending := ⟨fun _ _ _ ab bc => Nat.le_trans bc ab⟩

inductive RowTree where
  | x
  | n (row : RowData) (left right : RowTree)

def RowTree.valid : RowTree → Bool
  | .x => true
  | .n r l h => r.valid && l.valid && h.valid

def RowTree.seek (w : ℕ) : RowTree → RowData
  | .x => default
  | .n r l h => if w = r.w then r else if w < r.w then l.seek w else h.seek w

theorem RowTree.seek_valid (w : ℕ) : ∀ t : RowTree, t.valid = true → (t.seek w).valid = true
  | .x,_ => rfl
  | .n r l h,yes => by
    simp only [RowTree.valid,Bool.and_eq_true] at yes
    unfold RowTree.seek
    split
    · exact yes.1.1
    · split
      · exact l.seek_valid w yes.1.2
      · exact h.seek_valid w yes.2

structure GoodTree where
  tree : RowTree
  valid : tree.valid = true

end BudgetWalk



deriving instance Lean.ToExpr for BudgetWalk.RowData
deriving instance Lean.ToExpr for BudgetWalk.RowTree

namespace BudgetWalk.Literal
open Seed
def cells (w : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ × List ℕ × ℕ
  | 0, _, src, hs, fs => (src,hs,fs)
  | n+1, e, src, hs, fs =>
    let p := (w <<< e)-1
    let f := findHint p
    let v := match f with
      | some d => (d,src)
      | none => word 12 src
    let hs := if v.1==0 then (32*p+(jump p-1))::hs else hs
    cells w n (e+1) v.2 hs (fs+(v.1 <<< (40*(e-1))))
def rows : ℕ → ℕ → ℕ → List RowData
  | 0, _, _ => []
  | n+1, last, src =>
    let (v,src) := word 32 src
    let d := v/8
    let w := if last==0 then d else last+2*d
    let (k,src) := if v%8==7 then let (u,r) := word 3 src; (u+8,r) else (v%8+1,src)
    let (src,hs,fs) := cells w k 1 src [] 0
    ⟨w,k,hs,fs⟩ :: rows n w src
def balance : ℕ → ℕ → List RowData → RowTree × List RowData
  | 0,_,xs => (.x,xs)
  | depth+1,n,xs =>
    if n=0 then (.x,xs) else
      let (l,xs) := balance depth (n/2) xs
      match xs with
      | [] => (.x,[])
      | r::tail =>
        let (h,tail) := balance depth (n-1-n/2) tail
        (.n r l h,tail)

def page (n data : ℕ) : RowTree := (balance (n.log2+2) n (rows n 0 data)).1

inductive Index where
  | leaf (t : GoodTree)
  | fork (bound : ℕ) (l h : Index)

def Index.seek (w : ℕ) : Index → RowData
  | .leaf t => t.tree.seek w
  | .fork bound l h => if w < bound then l.seek w else h.seek w

theorem Index.valid (w : ℕ) : ∀ t : Index, (t.seek w).valid = true
  | .leaf t => t.tree.seek_valid w t.valid
  | .fork b l h => by
    simp only [Index.seek]; split <;> first | exact Index.valid w l | exact Index.valid w h



set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a0 : GoodTree := ⟨eval% page 256 Seed.v0,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a1 : GoodTree := ⟨eval% page 256 Seed.v1,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a2 : GoodTree := ⟨eval% page 256 Seed.v2,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a3 : GoodTree := ⟨eval% page 256 Seed.v3,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a4 : GoodTree := ⟨eval% page 256 Seed.v4,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a5 : GoodTree := ⟨eval% page 256 Seed.v5,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a6 : GoodTree := ⟨eval% page 256 Seed.v6,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a7 : GoodTree := ⟨eval% page 256 Seed.v7,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a8 : GoodTree := ⟨eval% page 256 Seed.v8,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a9 : GoodTree := ⟨eval% page 256 Seed.v9,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a10 : GoodTree := ⟨eval% page 256 Seed.v10,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a11 : GoodTree := ⟨eval% page 256 Seed.v11,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a12 : GoodTree := ⟨eval% page 256 Seed.v12,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a13 : GoodTree := ⟨eval% page 256 Seed.v13,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a14 : GoodTree := ⟨eval% page 256 Seed.v14,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a15 : GoodTree := ⟨eval% page 256 Seed.v15,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a16 : GoodTree := ⟨eval% page 256 Seed.v16,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a17 : GoodTree := ⟨eval% page 256 Seed.v17,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a18 : GoodTree := ⟨eval% page 256 Seed.v18,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a19 : GoodTree := ⟨eval% page 256 Seed.v19,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a20 : GoodTree := ⟨eval% page 256 Seed.v20,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a21 : GoodTree := ⟨eval% page 256 Seed.v21,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a22 : GoodTree := ⟨eval% page 256 Seed.v22,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a23 : GoodTree := ⟨eval% page 256 Seed.v23,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a24 : GoodTree := ⟨eval% page 256 Seed.v24,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a25 : GoodTree := ⟨eval% page 256 Seed.v25,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a26 : GoodTree := ⟨eval% page 256 Seed.v26,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a27 : GoodTree := ⟨eval% page 256 Seed.v27,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a28 : GoodTree := ⟨eval% page 256 Seed.v28,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a29 : GoodTree := ⟨eval% page 256 Seed.v29,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a30 : GoodTree := ⟨eval% page 256 Seed.v30,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a31 : GoodTree := ⟨eval% page 256 Seed.v31,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a32 : GoodTree := ⟨eval% page 256 Seed.v32,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a33 : GoodTree := ⟨eval% page 256 Seed.v33,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a34 : GoodTree := ⟨eval% page 256 Seed.v34,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a35 : GoodTree := ⟨eval% page 256 Seed.v35,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a36 : GoodTree := ⟨eval% page 256 Seed.v36,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a37 : GoodTree := ⟨eval% page 256 Seed.v37,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a38 : GoodTree := ⟨eval% page 256 Seed.v38,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a39 : GoodTree := ⟨eval% page 256 Seed.v39,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a40 : GoodTree := ⟨eval% page 256 Seed.v40,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a41 : GoodTree := ⟨eval% page 256 Seed.v41,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a42 : GoodTree := ⟨eval% page 256 Seed.v42,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a43 : GoodTree := ⟨eval% page 256 Seed.v43,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a44 : GoodTree := ⟨eval% page 256 Seed.v44,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a45 : GoodTree := ⟨eval% page 256 Seed.v45,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a46 : GoodTree := ⟨eval% page 256 Seed.v46,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a47 : GoodTree := ⟨eval% page 256 Seed.v47,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a48 : GoodTree := ⟨eval% page 256 Seed.v48,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a49 : GoodTree := ⟨eval% page 256 Seed.v49,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a50 : GoodTree := ⟨eval% page 256 Seed.v50,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a51 : GoodTree := ⟨eval% page 256 Seed.v51,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a52 : GoodTree := ⟨eval% page 256 Seed.v52,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a53 : GoodTree := ⟨eval% page 256 Seed.v53,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a54 : GoodTree := ⟨eval% page 256 Seed.v54,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a55 : GoodTree := ⟨eval% page 256 Seed.v55,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a56 : GoodTree := ⟨eval% page 256 Seed.v56,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a57 : GoodTree := ⟨eval% page 256 Seed.v57,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a58 : GoodTree := ⟨eval% page 256 Seed.v58,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a59 : GoodTree := ⟨eval% page 256 Seed.v59,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a60 : GoodTree := ⟨eval% page 256 Seed.v60,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a61 : GoodTree := ⟨eval% page 256 Seed.v61,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a62 : GoodTree := ⟨eval% page 256 Seed.v62,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a63 : GoodTree := ⟨eval% page 256 Seed.v63,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a64 : GoodTree := ⟨eval% page 256 Seed.v64,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a65 : GoodTree := ⟨eval% page 256 Seed.v65,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a66 : GoodTree := ⟨eval% page 256 Seed.v66,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a67 : GoodTree := ⟨eval% page 256 Seed.v67,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a68 : GoodTree := ⟨eval% page 256 Seed.v68,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a69 : GoodTree := ⟨eval% page 256 Seed.v69,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a70 : GoodTree := ⟨eval% page 256 Seed.v70,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a71 : GoodTree := ⟨eval% page 256 Seed.v71,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a72 : GoodTree := ⟨eval% page 256 Seed.v72,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a73 : GoodTree := ⟨eval% page 256 Seed.v73,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a74 : GoodTree := ⟨eval% page 256 Seed.v74,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a75 : GoodTree := ⟨eval% page 256 Seed.v75,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a76 : GoodTree := ⟨eval% page 256 Seed.v76,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a77 : GoodTree := ⟨eval% page 256 Seed.v77,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a78 : GoodTree := ⟨eval% page 256 Seed.v78,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a79 : GoodTree := ⟨eval% page 256 Seed.v79,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a80 : GoodTree := ⟨eval% page 256 Seed.v80,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a81 : GoodTree := ⟨eval% page 256 Seed.v81,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a82 : GoodTree := ⟨eval% page 256 Seed.v82,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a83 : GoodTree := ⟨eval% page 256 Seed.v83,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a84 : GoodTree := ⟨eval% page 256 Seed.v84,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a85 : GoodTree := ⟨eval% page 256 Seed.v85,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a86 : GoodTree := ⟨eval% page 256 Seed.v86,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a87 : GoodTree := ⟨eval% page 256 Seed.v87,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a88 : GoodTree := ⟨eval% page 256 Seed.v88,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a89 : GoodTree := ⟨eval% page 256 Seed.v89,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a90 : GoodTree := ⟨eval% page 256 Seed.v90,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a91 : GoodTree := ⟨eval% page 256 Seed.v91,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a92 : GoodTree := ⟨eval% page 256 Seed.v92,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a93 : GoodTree := ⟨eval% page 256 Seed.v93,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a94 : GoodTree := ⟨eval% page 256 Seed.v94,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a95 : GoodTree := ⟨eval% page 256 Seed.v95,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a96 : GoodTree := ⟨eval% page 256 Seed.v96,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a97 : GoodTree := ⟨eval% page 256 Seed.v97,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a98 : GoodTree := ⟨eval% page 256 Seed.v98,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a99 : GoodTree := ⟨eval% page 256 Seed.v99,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a100 : GoodTree := ⟨eval% page 256 Seed.v100,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a101 : GoodTree := ⟨eval% page 256 Seed.v101,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a102 : GoodTree := ⟨eval% page 256 Seed.v102,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a103 : GoodTree := ⟨eval% page 256 Seed.v103,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a104 : GoodTree := ⟨eval% page 256 Seed.v104,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a105 : GoodTree := ⟨eval% page 256 Seed.v105,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a106 : GoodTree := ⟨eval% page 256 Seed.v106,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a107 : GoodTree := ⟨eval% page 256 Seed.v107,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a108 : GoodTree := ⟨eval% page 256 Seed.v108,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a109 : GoodTree := ⟨eval% page 256 Seed.v109,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a110 : GoodTree := ⟨eval% page 256 Seed.v110,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a111 : GoodTree := ⟨eval% page 256 Seed.v111,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a112 : GoodTree := ⟨eval% page 256 Seed.v112,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a113 : GoodTree := ⟨eval% page 256 Seed.v113,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a114 : GoodTree := ⟨eval% page 256 Seed.v114,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a115 : GoodTree := ⟨eval% page 256 Seed.v115,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a116 : GoodTree := ⟨eval% page 256 Seed.v116,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a117 : GoodTree := ⟨eval% page 256 Seed.v117,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a118 : GoodTree := ⟨eval% page 256 Seed.v118,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a119 : GoodTree := ⟨eval% page 256 Seed.v119,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a120 : GoodTree := ⟨eval% page 256 Seed.v120,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a121 : GoodTree := ⟨eval% page 256 Seed.v121,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a122 : GoodTree := ⟨eval% page 256 Seed.v122,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a123 : GoodTree := ⟨eval% page 256 Seed.v123,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a124 : GoodTree := ⟨eval% page 256 Seed.v124,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a125 : GoodTree := ⟨eval% page 256 Seed.v125,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a126 : GoodTree := ⟨eval% page 256 Seed.v126,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a127 : GoodTree := ⟨eval% page 256 Seed.v127,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a128 : GoodTree := ⟨eval% page 256 Seed.v128,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a129 : GoodTree := ⟨eval% page 256 Seed.v129,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a130 : GoodTree := ⟨eval% page 256 Seed.v130,by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a131 : GoodTree := ⟨eval% page 3 Seed.v131,by decide +kernel⟩
def ix : Index := (.fork 48100186481 (.fork 1198461571 (.fork 70063229 (.fork 7407871 (.fork 954997 (.fork 155681 (.fork 27759 (.leaf a0) (.leaf a1)) (.fork 459971 (.leaf a2) (.leaf a3))) (.fork 3001087 (.fork 1837519 (.leaf a4) (.leaf a5)) (.fork 4965937 (.leaf a6) (.leaf a7)))) (.fork 26998549 (.fork 14851751 (.fork 10777601 (.leaf a8) (.leaf a9)) (.fork 19956323 (.leaf a10) (.leaf a11))) (.fork 43833617 (.fork 35009999 (.leaf a12) (.leaf a13)) (.fork 54722947 (.leaf a14) (.leaf a15))))) (.fork 313731533 (.fork 154410699 (.fork 103093531 (.fork 85274911 (.leaf a16) (.leaf a17)) (.fork 128162329 (.leaf a18) (.leaf a19))) (.fork 221069617 (.fork 190553079 (.leaf a20) (.leaf a21)) (.fork 258225841 (.leaf a22) (.leaf a23)))) (.fork 586149469 (.fork 431961961 (.fork 378195339 (.leaf a24) (.leaf a25)) (.fork 489346483 (.leaf a26) (.leaf a27))) (.fork 788464813 (.fork 643146829 (.leaf a28) (.leaf a29)) (.fork 889832863 (.leaf a30) (.fork 1023100321 (.leaf a31) (.leaf a32))))))) (.fork 7471543561 (.fork 3172769749 (.fork 2011576507 (.fork 1536427091 (.fork 1291723063 (.leaf a33) (.leaf a34)) (.fork 1736637751 (.leaf a35) (.leaf a36))) (.fork 2523963391 (.fork 2234103101 (.leaf a37) (.leaf a38)) (.fork 2765341351 (.leaf a39) (.leaf a40)))) (.fork 4928261309 (.fork 4036610087 (.fork 3482753023 (.leaf a41) (.leaf a42)) (.fork 4426099969 (.leaf a43) (.leaf a44))) (.fork 6113433577 (.fork 5446669849 (.leaf a45) (.leaf a46)) (.fork 6647496151 (.leaf a47) (.leaf a48))))) (.fork 17305690111 (.fork 11119806553 (.fork 9351515587 (.fork 8198660641 (.leaf a49) (.leaf a50)) (.fork 10167081823 (.leaf a51) (.leaf a52))) (.fork 13823337859 (.fork 12681898321 (.leaf a53) (.leaf a54)) (.fork 15581449969 (.leaf a55) (.leaf a56)))) (.fork 26553929701 (.fork 20710909361 (.fork 19499413057 (.leaf a57) (.leaf a58)) (.fork 24416180143 (.leaf a59) (.leaf a60))) (.fork 32919306823 (.fork 29766748337 (.leaf a61) (.leaf a62)) (.fork 37798648193 (.leaf a63) (.fork 41045593223 (.leaf a64) (.leaf a65)))))))) (.fork 1396150264297 (.fork 250543474729 (.fork 111214609609 (.fork 75296255263 (.fork 59533482527 (.fork 53108178943 (.leaf a66) (.leaf a67)) (.fork 65838488053 (.leaf a68) (.leaf a69))) (.fork 93718315991 (.fork 81730869637 (.leaf a70) (.leaf a71)) (.fork 102691306507 (.leaf a72) (.leaf a73)))) (.fork 164589942197 (.fork 138016323979 (.fork 125460026551 (.leaf a74) (.leaf a75)) (.fork 155094450499 (.leaf a76) (.leaf a77))) (.fork 206156857343 (.fork 192266019719 (.leaf a78) (.leaf a79)) (.fork 222611954023 (.leaf a80) (.leaf a81))))) (.fork 538201165963 (.fork 366368795581 (.fork 302392490493 (.fork 273809797213 (.leaf a82) (.leaf a83)) (.fork 325563304219 (.leaf a84) (.leaf a85))) (.fork 435896369023 (.fork 403186972057 (.leaf a86) (.leaf a87)) (.fork 484424190301 (.leaf a88) (.leaf a89)))) (.fork 824532271103 (.fork 654788850031 (.fork 603194274673 (.leaf a90) (.leaf a91)) (.fork 768010216201 (.leaf a92) (.leaf a93))) (.fork 1023721554161 (.fork 888481057291 (.leaf a94) (.leaf a95)) (.fork 1107556222841 (.leaf a96) (.fork 1248044514841 (.leaf a97) (.leaf a98))))))) (.fork 15238807043209 (.fork 4156247012737 (.fork 2377796711893 (.fork 1755386859553 (.fork 1606397108033 (.leaf a99) (.leaf a100)) (.fork 2007508943497 (.leaf a101) (.leaf a102))) (.fork 3080617137137 (.fork 2604897663811 (.leaf a103) (.leaf a104)) (.fork 3488157269969 (.leaf a105) (.leaf a106)))) (.fork 7620326471689 (.fork 5339460139393 (.fork 4800863106013 (.leaf a107) (.leaf a108)) (.fork 6571780933537 (.leaf a109) (.leaf a110))) (.fork 10490524075753 (.fork 9054364511779 (.leaf a111) (.leaf a112)) (.fork 13089412216729 (.leaf a113) (.leaf a114))))) (.fork 98113038584611 (.fork 34449256972241 (.fork 22530124967299 (.fork 18412883400623 (.leaf a115) (.leaf a116)) (.fork 27189622862473 (.leaf a117) (.leaf a118))) (.fork 54378958253929 (.fork 41982314414113 (.leaf a119) (.leaf a120)) (.fork 69809932918273 (.leaf a121) (.leaf a122)))) (.fork 536283114391681 (.fork 197018715160529 (.fork 133428256178143 (.leaf a123) (.leaf a124)) (.fork 307224364262611 (.leaf a125) (.leaf a126))) (.fork 2260292474768323 (.fork 975402986099953 (.leaf a127) (.leaf a128)) (.fork 8580588743163391 (.leaf a129) (.fork 59476112540072674531 (.leaf a130) (.leaf a131)))))))))
def pool (w : ℕ) := ix.seek w

theorem valid (w : ℕ) : (pool w).valid=true := Index.valid w ix

end BudgetWalk.Literal



namespace BudgetWalk.NarrowStart
open scoped BigOperators
def core : Finset ℕ := {5,7,11,13,19,23,31,43,71,137,547}
theorem cancel_core (P : Finset ℕ) (contains : core ⊆ P) (a : ℕ)
    (ledger : (∏ p ∈ P, (p + 1)) ∣ 2^a * 3^6 * ∏ p ∈ P.erase 547, p)
    (below : 2188 * (∏ p ∈ P, (p + 1)) < 4374 * ∏ p ∈ P, p)
    (near : 2^256 * 4374 * (∏ p ∈ P, p) ≤ (2^256+1) * 2188 * ∏ p ∈ P, (p+1)) :
    let Q := P \ core
    (∏ q ∈ Q, (q+1)) ∣ 2^a * 23376821 * ∏ q ∈ Q,q ∧
    67108864 * (∏ q ∈ Q, (q+1)) < 70130463 * ∏ q ∈ Q,q ∧
    2^256 * 70130463 * (∏ q ∈ Q,q) ≤ (2^256+1) * 67108864 * ∏ q ∈ Q,(q+1) := by
  dsimp only
  have hsucc := Finset.prod_sdiff (f := fun q : ℕ => q+1) contains
  have hprime := Finset.prod_sdiff (f := fun q : ℕ => q) contains
  have herase : core.erase 547 ⊆ P.erase 547 := by
    intro p hp
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1, contains (Finset.mem_erase.mp hp).2⟩
  have hsplit := Finset.prod_sdiff (f := fun q : ℕ => q) herase
  have hset : P.erase 547 \ core.erase 547 = P \ core := by
    ext q
    by_cases e : q = 547
    · subst q
      simp [core]
    · simp [Finset.mem_sdiff, Finset.mem_erase, e]
  rw [hset] at hsplit
  rw [show (∏ q ∈ core, (q+1)) = 29674714725089280 by decide +kernel] at hsucc
  rw [show (∏ q ∈ core, q) = 15512504139877745 by decide +kernel] at hprime
  rw [show (∏ q ∈ core.erase 547, q) = 28359239743835 by decide +kernel] at hsplit
  rw [← hsucc, ← hsplit] at ledger
  rw [← hsucc, ← hprime] at below near
  constructor
  · obtain ⟨w, hw⟩ := ledger
    refine ⟨33554432*w, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 884375415)
    calc
      _ = 2^a * 3^6 * ((∏ q ∈ P \ core, q) * 28359239743835) := by ring
      _ = _ := hw.trans (by ring)
  constructor <;> omega


theorem normalize {P : Finset ℕ} (pr : ∀ q∈P,q.Prime ∧ 3<q) (sub : core⊆P)
    (h17 : 17∉P) (h37 : 37∉P) (h47 : 47∉P) 
    (ld : ∃ a, (∏ p∈P,(p+1)) ∣ 2^a*3^6*∏ p∈P.erase 547,p)
    (strict : 2188*(∏ p∈P,(p+1))<4374*∏ p∈P,p)
    (near : 2^256*4374*(∏ p∈P,p) ≤ (2^256+1)*2188*∏ p∈P,(p+1)) :
    Feasible (P\core) [13,19,31,43,71] 48 (3*[13,19,31,43,71].prod) (2^26) := by
  obtain ⟨a,h⟩ := ld
  obtain ⟨div,hi,lo⟩ := cancel_core P sub a h strict near
  let T := P\core
  have out (q : ℕ) (hq : q∈T) : q∉core ∧ q≠17 ∧ q≠37 ∧ q≠47 := by
    obtain ⟨mem,abs⟩ := Finset.mem_sdiff.mp hq
    exact ⟨abs,(fun e => h17 (e ▸ mem)),(fun e => h37 (e ▸ mem)),(fun e => h47 (e ▸ mem))⟩
  have qual (q : ℕ) (hq : q∈T) := pr q (Finset.mem_sdiff.mp hq).1
  have init : Feasible T [13,19,31,43,71] 0 (3*[13,19,31,43,71].prod) (2^26) := by
    refine ⟨qual,?_,by decide,?_,?_,fun _ _ => Nat.zero_le _,⟨a,div⟩,hi,lo⟩
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide
    · intro q hq mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact (out _ mem).1 (by decide) | have := (qual _ mem).2; omega
    · intro q hq mem
      have hc := out _ mem
      have cover : fixed ⊆ core ∪ {17,37,47} := by decide
      have := cover hq
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at this
      rcases this with h|h
      · exact hc.1 h
      · rcases h with rfl|rfl|rfl <;> simp_all
  refine { init with floor := ?_ }
  intro q mem
  let p := T.min' ⟨q,mem⟩
  have pm : p∈T := Finset.min'_mem _ _
  have least (r : ℕ) (hr : r∈T) : p≤r := Finset.min'_le T _ hr
  apply le_trans _ (least q mem)
  by_contra! small
  obtain ⟨i,d,F,ip,hf,eq⟩ := least_shape init pm least
  have dp : 0 < d := Nat.pos_of_ne_zero (fun z => by rw [z, Nat.mul_zero] at eq; omega)
  have il : i < 6 := by
    by_contra! big
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) big
    have b := Nat.le_mul_of_pos_right (2^i) dp
    norm_num at a
    omega
  have check : ∀ j : Fin 6, 1≤j.val → ∀ z ∈ splits [13,19,31,43,71],
      let m := 2^j.val*z.1-1
      m<48 → 3 < m → m.Prime → m∈core ∪ {17,37,47} := by decide +kernel
  have ep : 2^i*d-1=p := by omega
  have covered := check ⟨i,il⟩ ip (d,F) hf
  simp only [Prod.fst,ep] at covered
  have got := covered small (qual p pm).2 (qual p pm).1
  have nots := out p pm
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at got
  rcases got with v|v
  · exact nots.1 v
  · rcases v with v|v|v <;> tauto
end BudgetWalk.NarrowStart

namespace BudgetWalk.WideStart
open scoped BigOperators
def core : Finset ℕ := {5,7,11,13,19,23,31,43,47,137,547}
theorem cancel_core (P : Finset ℕ) (contains : core ⊆ P) (a : ℕ)
    (ledger : (∏ p ∈ P, (p + 1)) ∣ 2^a * 3^6 * ∏ p ∈ P.erase 547, p)
    (below : 2188 * (∏ p ∈ P, (p + 1)) < 4374 * ∏ p ∈ P, p)
    (near : 2^256 * 4374 * (∏ p ∈ P, p) ≤ (2^256+1) * 2188 * ∏ p ∈ P, (p+1)) :
    let Q := P \ core
    (∏ q ∈ Q, (q+1)) ∣ 2^a * 46424391 * ∏ q ∈ Q,q ∧
    134217728 * (∏ q ∈ Q, (q+1)) < 139273173 * ∏ q ∈ Q,q ∧
    2^256 * 139273173 * (∏ q ∈ Q,q) ≤ (2^256+1) * 134217728 * ∏ q ∈ Q,(q+1) := by
  dsimp only
  have hsucc := Finset.prod_sdiff (f := fun q : ℕ => q+1) contains
  have hprime := Finset.prod_sdiff (f := fun q : ℕ => q) contains
  have herase : core.erase 547 ⊆ P.erase 547 := by
    intro p hp
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1, contains (Finset.mem_erase.mp hp).2⟩
  have hsplit := Finset.prod_sdiff (f := fun q : ℕ => q) herase
  have hset : P.erase 547 \ core.erase 547 = P \ core := by
    ext q
    by_cases e : q = 547
    · subst q
      simp [core]
    · simp [Finset.mem_sdiff, Finset.mem_erase, e]
  rw [hset] at hsplit
  rw [show (∏ q ∈ core, (q+1)) = 19783143150059520 by decide +kernel] at hsucc
  rw [show (∏ q ∈ core, q) = 10268840768651465 by decide +kernel] at hprime
  rw [show (∏ q ∈ core.erase 547, q) = 18773017858595 by decide +kernel] at hsplit
  rw [← hsucc, ← hsplit] at ledger
  rw [← hsucc, ← hprime] at below near
  constructor
  · obtain ⟨w, hw⟩ := ledger
    refine ⟨67108864*w, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 294791805)
    calc
      _ = 2^a * 3^6 * ((∏ q ∈ P \ core, q) * 18773017858595) := by ring
      _ = _ := hw.trans (by ring)
  constructor <;> omega


theorem normalize {P : Finset ℕ} (pr : ∀ q∈P,q.Prime ∧ 3<q) (sub : core⊆P)
    (h17 : 17∉P) (h37 : 37∉P) 
    (ld : ∃ a, (∏ p∈P,(p+1)) ∣ 2^a*3^6*∏ p∈P.erase 547,p)
    (strict : 2188*(∏ p∈P,(p+1))<4374*∏ p∈P,p)
    (near : 2^256*4374*(∏ p∈P,p) ≤ (2^256+1)*2188*∏ p∈P,(p+1)) :
    Feasible (P\core) [3,13,19,31,43,47] 48 (3*[3,13,19,31,43,47].prod) (2^27) := by
  obtain ⟨a,h⟩ := ld
  obtain ⟨div,hi,lo⟩ := cancel_core P sub a h strict near
  let T := P\core
  have out (q : ℕ) (hq : q∈T) : q∉core ∧ q≠17 ∧ q≠37 := by
    obtain ⟨mem,abs⟩ := Finset.mem_sdiff.mp hq
    exact ⟨abs,(fun e => h17 (e ▸ mem)),(fun e => h37 (e ▸ mem))⟩
  have qual (q : ℕ) (hq : q∈T) := pr q (Finset.mem_sdiff.mp hq).1
  have init : Feasible T [3,13,19,31,43,47] 0 (3*[3,13,19,31,43,47].prod) (2^27) := by
    refine ⟨qual,?_,by decide,?_,?_,fun _ _ => Nat.zero_le _,⟨a,div⟩,hi,lo⟩
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · intro q hq mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (out _ mem).1 (by decide) | have := (qual _ mem).2; omega
    · intro q hq mem
      have hc := out _ mem
      have cover : fixed ⊆ core ∪ {17,37} := by decide
      have := cover hq
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at this
      rcases this with h|h
      · exact hc.1 h
      · rcases h with rfl|rfl <;> simp_all
  refine { init with floor := ?_ }
  intro q mem
  let p := T.min' ⟨q,mem⟩
  have pm : p∈T := Finset.min'_mem _ _
  have least (r : ℕ) (hr : r∈T) : p≤r := Finset.min'_le T _ hr
  apply le_trans _ (least q mem)
  by_contra! small
  obtain ⟨i,d,F,ip,hf,eq⟩ := least_shape init pm least
  have dp : 0 < d := Nat.pos_of_ne_zero (fun z => by rw [z, Nat.mul_zero] at eq; omega)
  have il : i < 6 := by
    by_contra! big
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) big
    have b := Nat.le_mul_of_pos_right (2^i) dp
    norm_num at a
    omega
  have check : ∀ j : Fin 6, 1≤j.val → ∀ z ∈ splits [3,13,19,31,43,47],
      let m := 2^j.val*z.1-1
      m<48 → 3 < m → m.Prime → m∈core ∪ {17,37} := by decide +kernel
  have ep : 2^i*d-1=p := by omega
  have covered := check ⟨i,il⟩ ip (d,F) hf
  simp only [Prod.fst,ep] at covered
  have got := covered small (qual p pm).2 (qual p pm).1
  have nots := out p pm
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at got
  rcases got with v|v
  · exact nots.1 v
  · rcases v with v|v <;> tauto
end BudgetWalk.WideStart


/-! Subsets of reserves and their residual lists in the H4 walk. -/
namespace BudgetWalk.Ambient

theorem picked : ∀ {O F : List ℕ} {w : ℕ}, (w,F) ∈ splits O →
    ∃ S : List ℕ, S.Sublist O ∧ S.prod = w ∧ S.length + F.length = O.length
  | [], F, w, sp => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at sp
    exact ⟨[],List.Sublist.slnil,by simp [sp.1],by simp [sp.2]⟩
  | c::cs,F,w,sp => by
    rcases List.mem_append.mp sp with h|h
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      obtain ⟨S,sub,prod,len⟩ := picked hv
      exact ⟨S,sub.cons c,prod,by simp only [List.length_cons]; omega⟩
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      obtain ⟨S,sub,prod,len⟩ := picked hv
      exact ⟨c::S,sub.cons_cons c,by simp [prod],by simp only [List.length_cons]; omega⟩

def remains (O : List ℕ) (w : ℕ) := O.filter (fun c => w%c != 0)

theorem rest : ∀ {O F : List ℕ} {w : ℕ},
    (∀ q ∈ O, Nat.Prime q) → O.Nodup → (w,F) ∈ splits O → remains O w = F
  | [],F,w,pr,nd,sp => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at sp
    simpa [remains] using sp.2.symm
  | c::cs,F,w,pr,nd,sp => by
    obtain ⟨nc,nd'⟩ := List.nodup_cons.mp nd
    have pc := pr c List.mem_cons_self
    have ps : ∀ q ∈ cs, Nat.Prime q := fun q h => pr q (List.mem_cons_of_mem _ h)
    have ncprod : ¬ c ∣ cs.prod := by
      intro hd
      obtain ⟨q,hq,dq⟩ := (_root_.Prime.dvd_prod_iff (Nat.prime_iff.mp pc)).mp hd
      exact nc ((Nat.prime_dvd_prime_iff_eq pc (ps q hq)).mp dq ▸ hq)
    rcases List.mem_append.mp sp with h|h
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      have nv : ¬ c ∣ v := fun d => ncprod (d.trans ⟨G.prod,(split_resources hv).2⟩)
      have m : v%c != 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using nv
      simpa [remains,List.filter_cons,m] using congrArg (List.cons c) (rest ps nd' hv)
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      have hfilter : remains cs (c*v) = remains cs v := by
        apply List.filter_congr
        intro q hq
        have npc : ¬ q ∣ c := fun h => nc (((Nat.prime_dvd_prime_iff_eq (ps q hq) pc).mp h) ▸ hq)
        have iff : q ∣ c*v ↔ q ∣ v := by rw [(ps q hq).dvd_mul]; simp [npc]
        apply Bool.eq_iff_iff.mpr
        simp only [bne_iff_ne]
        simpa only [Nat.dvd_iff_mod_eq_zero] using not_congr iff
      simpa [remains,List.filter_cons,Nat.mul_mod_right] using (hfilter.trans (rest ps nd' hv))

end BudgetWalk.Ambient



/-! Intersecting freely chosen masks bounds the range required of every subproduct. -/
namespace BudgetWalk.Mask

def fold (tag : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | m,[] => m
  | m,q::qs => fold tag (m &&& tag q) qs

theorem bit (tag : ℕ → ℕ) (i : ℕ) : ∀ m S,
    (fold tag m S).testBit i = true ↔ m.testBit i = true ∧ ∀ q ∈ S,(tag q).testBit i = true
  | m,[] => by simp [fold]
  | m,q::qs => by
    rw [fold,bit tag i,Nat.testBit_and]
    simp only [Bool.and_eq_true,List.mem_cons,forall_eq_or_imp]
    tauto

theorem smaller (tag : ℕ → ℕ) (m : ℕ) {S O : List ℕ} (sub : S ⊆ O) :
    fold tag m O ≤ fold tag m S := by
  apply Nat.le_of_testBit
  intro i b
  obtain ⟨start,all⟩ := (bit tag i m O).mp b
  exact (bit tag i m S).mpr ⟨start,fun q h => all q (sub h)⟩

theorem fold_le (tag : ℕ → ℕ) (m : ℕ) (S : List ℕ) : fold tag m S ≤ m :=
  Nat.le_of_testBit (fun i h => ((bit tag i m S).mp h).1)

namespace BitRank
def index (w : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,m =>
    let t := w*(2^k)
    if m < (1 <<< t) then index w k m else 2^k+index w k (m >>> t)

theorem bound (w : Nat) : ∀ k m,index w k m<2^k
  | 0,_ => by simp [index]
  | k+1,m => by
    simp only [index]; split
    · have := bound w k m; rw [Nat.pow_succ]; omega
    · have := bound w k (m >>> (w*2^k)); rw [Nat.pow_succ]; omega

theorem mono (w : Nat) : ∀ k,Monotone (index w k)
  | 0 => fun _ _ _ => le_rfl
  | k+1 => by
    intro a b le
    simp only [index]
    split <;> split
    · exact mono w k le
    · have := bound w k a; omega
    · omega
    · exact Nat.add_le_add_left (mono w k (by simp only [Nat.shiftRight_eq_div_pow];exact Nat.div_le_div_right le)) _
end BitRank

structure Levels where
  width : Nat
  count : Nat
  data : Nat
  deriving Lean.ToExpr
namespace Levels
def value (t : Levels) (i : Nat) := (t.data >>> (t.width*i)) % 2^t.width
def rank (t : Levels) (stride mask : Nat) := min (BitRank.index stride 8 mask) (t.count-1)
def quick (t : Levels) (stride mask : Nat) := if mask=0 then 0 else t.value (t.rank stride mask)
def sorted (t : Levels) := (List.range (t.count-1)).all (fun i => t.value i ≤ t.value (i+1))

theorem ascending {t : Levels} (h : t.sorted=true) {i j : Nat} (hij : i≤j) (hj : j≤t.count-1) :
    t.value i≤t.value j := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    exact le_rfl
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
    · have next := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
      exact (ih (by omega) (by omega)).trans (of_decide_eq_true next)

theorem ordered {t : Levels} (h : t.sorted=true) (stride : Nat) {x y : Nat} (le : x≤y) :
    quick t stride x ≤ quick t stride y := by
  by_cases hx : x=0
  · simp [quick,hx]
  · have hy : y≠0 := by omega
    simp only [quick,hx,hy,if_false]
    apply ascending h _ (min_le_right _ _)
    have step := BitRank.mono stride 8 le
    unfold rank
    omega
end Levels

def Levels.cap (t : Levels) (m : Nat) := t.quick 80 m
theorem Levels.monotone (t : Levels) (h : t.sorted=true) : Monotone t.cap := fun _ _ le => Levels.ordered h 80 le

def scan (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) :
    List ℕ → ℕ → ℕ → ℕ → Bool
  | [],_,_,_ => true
  | q::qs,d,m,n =>
    scan tag bound test qs d m n &&
    (let v := q*d
     let a := m &&& tag q
     if 2*v ≤ bound.cap a then test v a (n+1) && scan tag bound test qs v a (n+1) else true)

theorem scan_sound (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true) :
    ∀ {S U : List ℕ}, S.Sublist U → ∀ d m n, (∀ q ∈ S, 0<q) →
      test d m n = true → 2*(d*S.prod) ≤ bound.cap (fold tag m S) →
      scan tag bound test U d m n = true →
      test (d*S.prod) (fold tag m S) (n+S.length) = true := by
  intro S U sub
  induction sub with
  | slnil => intro d m n _ ok _ _; simpa [fold] using ok
  | cons q _ prev =>
    intro d m n pos first lim ok
    simp only [scan,Bool.and_eq_true] at ok
    exact prev d m n pos first lim ok.1
  | @cons_cons S U q _ prev =>
    intro d m n pos first lim ok
    simp only [fold,List.prod_cons,List.length_cons] at lim ⊢
    let m' := m &&& tag q
    have pst : ∀ v ∈ S, 0<v := fun v h => pos v (List.mem_cons_of_mem _ h)
    have spr : 0 < S.prod := by
      clear * - pst
      induction S with
      | nil => simp
      | cons z zs ih => exact Nat.mul_pos (pst _ (by simp)) (ih (fun v h => pst v (List.mem_cons_of_mem _ h)))
    have eq : d*(q*S.prod)=(q*d)*S.prod := by ring
    rw [eq] at lim ⊢
    have maxcap := bound.monotone hm (fold_le tag m' S)
    have le : 2*(q*d) ≤ bound.cap m' := calc
      _ ≤ 2*((q*d)*S.prod) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ spr)
      _ ≤ _ := lim.trans maxcap
    simp only [scan,Bool.and_eq_true] at ok
    have yes := ok.2
    change (if 2*(q*d) ≤ bound.cap m' then test (q*d) m' (n+1) && scan tag bound test U (q*d) m' (n+1) else true)=true at yes
    rw [if_pos le] at yes
    simp only [Bool.and_eq_true] at yes
    have got := prev (q*d) m' (n+1) pst yes.1 lim yes.2
    simpa only [m',Nat.add_right_comm n 1 S.length,Nat.add_assoc] using got

end BudgetWalk.Mask



/-! Prune a sorted reserve suffix at the first product above the current bound. -/
namespace BudgetWalk.Mask

def fast (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [],_,_,_,_ => true
  | q::qs,d,m,n,cap =>
    let v := q*d
    if cap < 2*v then true else
      fast tag bound test qs d m n cap &&
      (let a := m &&& tag q
       let h := bound.cap a
       if 2*v ≤ h then test v a (n+1) && fast tag bound test qs v a (n+1) h else true)

theorem skip (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true)
    (d m n : ℕ) : ∀ U, (∀ q ∈ U,bound.cap m < 2*(q*d)) → scan tag bound test U d m n = true
  | [],_ => rfl
  | q::qs,h => by
    have sm := bound.monotone hm (Nat.and_le_left (n:=m) (m:=tag q))
    have fail : ¬ 2*(q*d) ≤ bound.cap (m &&& tag q) := by have := h q (by simp); omega
    simp only [scan,if_neg fail,Bool.and_true]
    exact skip tag bound test hm d m n qs (fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem fast_eq (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true) :
    ∀ U d m n, U.Pairwise (· ≤ ·) →
      fast tag bound test U d m n (bound.cap m) = scan tag bound test U d m n
  | [],_,_,_,_ => rfl
  | q::qs,d,m,n,sort => by
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sort
    by_cases high : bound.cap m < 2*(q*d)
    · rw [skip tag bound test hm d m n (q::qs)]
      · simp [fast,high]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | h
        · exact high
        · exact high.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (first _ h)))
    · simp only [fast,if_neg high,scan,fast_eq tag bound test hm qs d m n tail]
      split
      · rw [fast_eq tag bound test hm qs _ _ _ tail]
      · rfl

end BudgetWalk.Mask


namespace BudgetWalk.Ambient
open Mask
structure Key where
  N : ℕ
  t : ℕ
  O : List ℕ
  deriving Lean.ToExpr

def children (U : ℕ) : List Entry → ℕ → ℕ → List Entry
  | [],_,_ => []
  | e::es,X,Y =>
    let a := X*(e.j*e.p-1)
    let b := Y*(e.j*(e.p+1))
    let tail := children U es a b
    if e.p < U ∧ a ≤ b then e::tail else tail

def highTree (a : Array (ℕ × ℕ)) (_depth _lo _hi : ℕ) : Levels := Id.run do
  let hs := (a.extract 1 a.size).map Prod.snd
  let w := (hs.foldl max 0).log2+1
  return ⟨w,hs.size,hs.foldr (fun v z => v+(z <<< w)) 0⟩

def products (H : ℕ) (O : List ℕ) : List (ℕ × ℕ) := O.foldl (fun ds q =>
  ds ++ ds.filterMap (fun x => if 2*q*x.1 ≤ H then some (q*x.1,x.2+1) else none)) [(1,0)]

end BudgetWalk.Ambient



/-! Additive integer upper bounds for the deficit of a product. -/
namespace BudgetWalk.Loss

def scale : Nat := 2^56

theorem compose {Q a b A B f F : Nat} (lb : b≤a)
    (x : Q*a ≤ Q*b+a*f) (y : Q*A ≤ Q*B+A*F) :
    Q*(a*A) ≤ Q*(b*B)+(a*A)*(f+F) := by
  calc
    Q*(a*A) = (Q*a)*A := by ring
    _ ≤ (Q*b+a*f)*A := Nat.mul_le_mul_right _ x
    _ = b*(Q*A)+a*A*f := by ring
    _ ≤ b*(Q*B+A*F)+a*A*f := Nat.add_le_add_right (Nat.mul_le_mul_left _ y) _
    _ = Q*(b*B)+b*(A*F)+a*A*f := by ring
    _ ≤ Q*(b*B)+a*(A*F)+a*A*f :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ lb) _) _
    _ = Q*(b*B)+(a*A)*(f+F) := by ring

def up (j p : Nat) := j*(p+1)
def down (j p : Nat) := j*p-1
def fee (j p : Nat) := scale*(j+1)/up j p+1
def bigFee (e H : Nat) := scale*(2*e+4)/(H+1)+1

theorem row (j p : Nat) (hj : 1 ≤ j) (hp : 2 ≤ p) :
    scale*up j p ≤ scale*down j p+up j p*fee j p := by
  have pos : 0 < up j p := Nat.mul_pos (by omega) (by omega)
  have cost := Nat.lt_mul_div_succ (scale*(j+1)) pos
  have posp := Nat.mul_pos (show 0<j by omega) (show 0<p by omega)
  have split : up j p = down j p+(j+1) := by
    simp only [up,down,Nat.mul_add,Nat.mul_one]; omega
  calc
    scale*up j p = scale*down j p+scale*(j+1) := by rw [split,Nat.mul_add]
    _ ≤ scale*down j p+up j p*fee j p := Nat.add_le_add_left (Nat.le_of_lt cost) _

theorem combineList (next : Nat → Nat) (fees : Nat → Nat)
    (h : ∀ p,2≤p → scale * up (next p) p ≤ scale * down (next p) p + up (next p) p * fees p) :
    ∀ xs : List Nat, (∀q ∈ xs, 2≤q) →
      scale*(xs.map (fun p => up (next p) p)).prod ≤
      scale*(xs.map (fun p => down (next p) p)).prod+
        (xs.map (fun p => up (next p) p)).prod*(xs.map fees).sum
  | [],_ => by simp
  | p::ps,pr => by
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    apply compose _ (h p (pr p (by simp))) (combineList next fees h ps (fun q h => pr q (by simp [h])))
    simp only [up,down,Nat.mul_add,Nat.mul_one]; omega

theorem conclude {Q c b u l f : Nat} (pos : 0<u)
    (canReach : c*l ≤ b*u) (loss : Q*u ≤ Q*l+u*f) : Q*c ≤ Q*b+c*f := by
  apply Nat.le_of_mul_le_mul_right (c:=u) _ pos
  calc
    Q*c*u = c*(Q*u) := by ring
    _ ≤ c*(Q*l+u*f) := Nat.mul_le_mul_left _ loss
    _ = Q*(c*l)+c*u*f := by ring
    _ ≤ Q*(b*u)+c*u*f := Nat.add_le_add_right (Nat.mul_le_mul_left _ canReach) _
    _ = (Q*b+c*f)*u := by ring

end BudgetWalk.Loss



/-! The loss certificate uses only integer products and the checked chain bounds. -/
namespace BudgetWalk.Loss

theorem big (e H : Nat) (high : 5 ≤ H) :
    scale*(H+1)^(e+1) ≤ scale*((H-1)^e*(H-3))+(H+1)^(e+1)*bigFee e H := by
  have a : H-3+4=H+1 := by omega
  have b : H-3+2=H-1 := by omega
  have h := tail_loss (H-3) e
  rw [a,b] at h
  have f := Nat.le_of_lt (Nat.lt_mul_div_succ (scale*(2*e+4)) (by omega : 0<H+1))
  calc
    _ ≤ scale*((H-1)^e*(H-3)+(2*e+4)*(H+1)^e) := Nat.mul_le_mul_left _ h
    _ = scale*((H-1)^e*(H-3)) + (scale*(2*e+4))*(H+1)^e := by ring
    _ ≤ scale*((H-1)^e*(H-3)) + ((H+1)*bigFee e H)*(H+1)^e :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ f) _
    _ = _ := by rw [pow_succ]; ring

theorem additive {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    scale*(2^256*A) ≤ scale*((2^256+1)*B) +
      (2^256*A)*(bigFee O.length H+(qs.map (fun p => fee (jump p) p)).sum) := by
  have reach := reach_numbers s high qs cp cover
  let U := (qs.map (fun p => up (jump p) p)).prod
  let D := (qs.map (fun p => down (jump p) p)).prod
  have all := combineList jump (fun p => fee (jump p) p) (fun p hp => row _ _ (jump_pos p) hp) qs cp
  have bigU : (H-1)^O.length*(H-3) ≤ (H+1)^(O.length+1) := by
    rw [pow_succ]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  have price := compose bigU (big O.length H high) all
  have posU : 0<U := List.prod_pos (fun v hv => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact Nat.mul_pos (by have := jump_pos p; omega) (by omega))
  apply conclude (u:=(H+1)^(O.length+1)*U) (l:=(H-1)^O.length*(H-3)*D)
    (Nat.mul_pos (Nat.pow_pos (by omega)) posU) _ price
  simpa only [U,D,up,down,Nat.mul_assoc] using reach

end BudgetWalk.Loss



/-! A packed prefix sum performs independent, carry-free integer sums in many states. -/
namespace BudgetWalk.Lanes

def base : Nat := 2^80
def spread : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,m => m%2 + base * spread n (m/2)

def packed (n : Nat) (xs : List (Nat × Nat)) := (xs.map (fun x => spread n x.1*x.2)).sum
def total (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum
def lane (i : Nat) (xs : List (Nat × Nat)) :=
  (xs.map (fun x => if x.1.testBit i then x.2 else 0)).sum
def advance (xs : List (Nat × Nat)) := xs.map (fun x => (x.1/2,x.2))
def digit (data i : Nat) := (data >>> (80*i))%base

theorem lane_le (i : Nat) : ∀ xs, lane i xs ≤ total xs
  | [] => by simp [lane,total]
  | x::xs => by
    simp only [lane,total,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ (lane_le i xs)
    split <;> omega

theorem step (n : Nat) : ∀ xs, packed (n+1) xs = lane 0 xs + base*packed n (advance xs)
  | [] => by simp [packed,lane,advance]
  | (m,v)::xs => by
    change (m%2+base*spread n (m/2))*v+packed (n+1) xs =
      ((if m.testBit 0 then v else 0)+lane 0 xs)+base*(spread n (m/2)*v+packed n (advance xs))
    rw [step n xs]
    have value : (if m.testBit 0 then v else 0) = (m%2)*v := by
      cases bit : m.testBit 0 with
      | false =>
        have odd := Nat.mod_two_eq_one_iff_testBit_zero (x:=m)
        simp [bit] at odd
        simp [odd]
      | true =>
        have odd := (Nat.mod_two_eq_one_iff_testBit_zero (x:=m)).mpr bit
        simp [odd]
    rw [value]; ring

theorem total_advance (xs) : total (advance xs)=total xs := by
  simp [total,advance,List.map_map,Function.comp_def]

theorem lane_advance (i : Nat) (xs) : lane i (advance xs)=lane (i+1) xs := by
  simp only [lane,advance,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [show x.1/2=x.1 >>> 1 by rw [Nat.shiftRight_eq_div_pow]]
  simp [Nat.testBit_shiftRight,Nat.add_comm]

theorem digit_succ (d i : Nat) : digit d (i+1) = digit (d/base) i := by
  simp only [digit,Nat.shiftRight_eq_div_pow,base,Nat.div_div_eq_div_mul]
  rw [Nat.mul_succ,pow_add,Nat.mul_comm (2^(80*i))]

theorem extracted : ∀ n i xs, i<n → total xs < base → digit (packed n xs) i=lane i xs
  | 0,_,_,lt,_ => by omega
  | n+1,0,xs,_,small => by
    rw [step]
    simp only [digit,Nat.mul_zero,Nat.shiftRight_zero,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt ((lane_le 0 xs).trans_lt small)
  | n+1,i+1,xs,lt,small => by
    rw [digit_succ,step,Nat.add_mul_div_left _ _ (by decide : 0<base)]
    rw [Nat.div_eq_of_lt ((lane_le 0 xs).trans_lt small),Nat.zero_add]
    rw [extracted n i (advance xs) (by omega) (by rwa [total_advance]),lane_advance]

end BudgetWalk.Lanes



/-! A sparse state mask is already in the correct base for carry-free fee sums. -/
namespace BudgetWalk.Lanes
def basis : Nat → Nat
  | 0 => 0
  | n+1 => 1+base*basis n

def compress : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,m => m%2+2*compress n (m/base)

theorem sparseDigits {n m : Nat} (h : (m &&& basis (n+1))=m) :
    m%base=m%2 ∧ ((m/base) &&& basis n)=m/base := by
  have low := congrArg (fun v : Nat => v%base) h
  simp only [basis,base,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left] at low
  have one : 1%2^80=1 := by decide
  have two : 2 ∣ base := by decide
  rw [one,Nat.and_one_is_mod] at low
  have hi := congrArg (fun v : Nat => v >>> 80) h
  rw [Nat.shiftRight_and_distrib] at hi
  simp only [Nat.shiftRight_eq_div_pow] at hi
  change m/base &&& ((1+base*basis n)/base)=m/base at hi
  have v : 0<base := by decide
  rw [Nat.add_mul_div_left _ _ v,show 1/base=0 by decide,Nat.zero_add] at hi
  change m%base%2=m%base at low
  rw [Nat.mod_mod_of_dvd _ two] at low
  exact ⟨low.symm,hi⟩

theorem recovers : ∀ n m, (m &&& basis n)=m → spread n (compress n m)=m
  | 0,m,h => by simpa [basis,spread,compress] using h
  | n+1,m,h => by
    obtain ⟨lo,hi⟩ := sparseDigits h
    have small := Nat.mod_lt m (by decide : 0<2)
    simp only [compress,spread,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0<2)]
    rw [Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small,Nat.zero_add,recovers n _ hi,←lo,Nat.mod_add_div]

theorem compressedBit : ∀ n m i, i<n → (compress n m).testBit i=m.testBit (80*i)
  | 0,_,_,lt => by omega
  | n+1,m,0,_ => by
    rw [Nat.mul_zero,compress]
    apply Bool.eq_iff_iff.mpr
    rw [←Nat.mod_two_eq_one_iff_testBit_zero,←Nat.mod_two_eq_one_iff_testBit_zero,Nat.add_mul_mod_self_left,Nat.mod_mod]
  | n+1,m,i+1,lt => by
    rw [compress,←Nat.testBit_div_two]
    have small := Nat.mod_lt m (by decide : 0<2)
    rw [Nat.add_mul_div_left _ _ (by decide : 0<2),Nat.div_eq_of_lt small,Nat.zero_add]
    rw [compressedBit n _ i (by omega),show m/base=m >>> 80 by rw [Nat.shiftRight_eq_div_pow]; rfl,Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm]

end BudgetWalk.Lanes


namespace BudgetWalk.Lanes

structure Charge where
  p : Nat
  mask : Nat
  value : Nat
  w : Nat := 1
  j : Nat := 1
  i : Nat := 0
  deriving DecidableEq, Lean.ToExpr

def Charge.pair (a : Charge) := (a.mask,a.value)
end BudgetWalk.Lanes



/-! Each sparse prefix contains both the number and the cost of the active rows. -/
namespace BudgetWalk.Prices
open Lanes Loss

def radix : Nat := 65536
def token (fee : Nat) := 1+radix*fee
def stamped (i : Nat) (xs : List Charge) := xs.filter (fun a => a.mask.testBit (80*i))
def totalValue (xs : List Charge) := (xs.map Charge.value).sum

def compact (n : Nat) (xs : List Charge) :=
  xs.map (fun x => (compress n x.mask,x.value))

theorem replaceMask (n : Nat) (xs : List Charge) (ok : ∀ a ∈ xs,a.mask &&& basis n=a.mask) :
    (xs.map (fun x => x.mask*x.value)).sum=packed n (compact n xs) := by
  simp only [packed,compact,List.map_map,Function.comp_def]
  congr 1
  exact List.map_congr_left (fun x hx => by rw [recovers n x.mask (ok x hx)])

theorem activeValue (n i : Nat) (idx : i<n) : ∀ xs, lane i (compact n xs) = totalValue (stamped i xs)
  | [] => rfl
  | a::xs => by
    change (if (compress n a.mask).testBit i then a.value else 0)+lane i (compact n xs)=_
    rw [compressedBit n _ i idx,activeValue n i idx xs]
    simp only [stamped,List.filter_cons]
    split <;> simp_all [totalValue]

theorem exactDigit (n i : Nat) (xs : List Charge) (idx : i<n) (ok : ∀ a ∈ xs,a.mask &&& basis n=a.mask)
    (small : totalValue xs < base) :
    digit ((xs.map (fun x => x.mask*x.value)).sum) i=totalValue (stamped i xs) := by
  rw [replaceMask n xs ok,extracted n i _ idx,activeValue n i idx]
  simpa [total,compact,totalValue,List.map_map,Function.comp_def] using small

theorem splitToken (xs : List Charge) (fee : Charge → Nat)
    (correct : ∀ a ∈ xs,a.value=token (fee a)) :
    totalValue xs=xs.length+radix*(xs.map fee).sum := by
  induction xs with
  | nil => simp [totalValue]
  | cons a xs ih =>
    change a.value+totalValue xs=_ 
    rw [correct a (by simp),ih (fun b hb => correct _ (List.mem_cons_of_mem _ hb))]
    simp only [List.length_cons,List.map_cons,List.sum_cons,token,Nat.mul_add]
    omega

def before (k : Nat) (xs : List Charge) := xs.filter (fun a => a.p<k)
def window (l h : Nat) (xs : List Charge) := xs.filter (fun a => decide (l≤a.p ∧ a.p<h))

theorem splitWindow (l h i : Nat) (lh : l≤h) : ∀ xs,
    totalValue (stamped i (before h xs)) =
    totalValue (stamped i (before l xs))+totalValue (stamped i (window l h xs))
  | [] => rfl
  | a::xs => by
    have ih := splitWindow l h i lh xs
    by_cases bit : a.mask.testBit (80*i)
    all_goals by_cases low : a.p < l
    all_goals by_cases high : a.p < h
    all_goals simp_all [before,window,stamped,totalValue,List.filter_cons,Bool.and_eq_true,Nat.not_le,Nat.not_lt]
    all_goals omega

end BudgetWalk.Prices


/-! Certified sparse prefix queries over sorted candidate primes. -/
namespace BudgetWalk.Book
open Lanes Prices
inductive Prefix where
  | nil
  | node (a : Charge) (sum : Nat) (left right : Prefix)
  deriving Lean.ToExpr

def Prefix.items : Prefix → List Charge
  | .nil => []
  | .node a _ l r => l.items ++ a :: r.items

def Prefix.ok (n lo hi : Nat) : Prefix → Bool
  | .nil => true
  | .node a _ l r => decide (lo ≤ a.p ∧ a.p < hi) && l.ok n lo a.p && r.ok n (a.p+1) hi

def cost (n : Nat) (xs : List Charge) := (xs.map (fun a => a.mask*a.value)).sum

def Prefix.read (n k : Nat) (t : Prefix) := cost n (t.items.filter (fun a => a.p<k))

theorem bounds {n lo hi : Nat} : ∀ t : Prefix, t.ok n lo hi=true →
    ∀ a ∈ t.items, lo ≤ a.p ∧ a.p < hi
  | .nil,_,a,h => by simp [Prefix.items] at h
  | .node x v l r,ok,a,h => by
    simp only [Prefix.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    change a ∈ l.items++x::r.items at h
    rcases List.mem_append.mp h with left | right
    · have b := bounds l ok.1.2 a left
      exact ⟨b.1,b.2.trans ok.1.1.2⟩
    · rcases List.mem_cons.mp right with rfl | right
      · exact ok.1.1
      · have b := bounds r ok.2 a right
        exact ⟨ok.1.1.1.trans ((Nat.le_succ _).trans b.1),b.2⟩

theorem prefixValue {n lo hi k : Nat} (t : Prefix) (_ : t.ok n lo hi=true) :
    t.read n k=cost n (t.items.filter (fun a => a.p<k)) := rfl

theorem price_order {n lo hi : Nat} : ∀ t : Prefix,t.ok n lo hi=true → t.items.Pairwise (fun a b => a.p≤b.p)
  | .nil,_ => by simp [Prefix.items]
  | .node x _ l r,yes => by
    simp only [Prefix.ok,Bool.and_eq_true] at yes
    apply List.pairwise_append.mpr
    refine ⟨price_order l yes.1.2,List.pairwise_cons.mpr ⟨?_,price_order r yes.2⟩,?_⟩
    · intro a ha
      exact (Nat.le_succ _).trans (bounds r yes.2 _ ha).1
    · intro a ha b hb
      have left := (bounds l yes.1.2 a ha).2
      rcases List.mem_cons.mp hb with rfl | rest
      · exact left.le
      · have right := (bounds r yes.2 _ rest).1
        omega

def Prefix.find (p : Nat) : Prefix → Option Charge
  | .nil => none
  | .node x _ l r => if p<x.p then l.find p else if x.p<p then r.find p else some x

theorem find_mem {p : Nat} {x : Charge} : ∀ t : Prefix,t.find p=some x → x ∈ t.items
  | .nil,h => by simp [Prefix.find] at h
  | .node a v l r,h => by
    simp only [Prefix.find] at h
    simp only [Prefix.items,List.mem_append,List.mem_cons]
    split at h
    · exact Or.inl (find_mem l h)
    split at h
    · exact Or.inr (Or.inr (find_mem r h))
    · exact Or.inr (Or.inl (Option.some.inj h).symm)

theorem found {n lo hi : Nat} : ∀ t : Prefix,t.ok n lo hi=true → ∀ a ∈ t.items,t.find a.p=some a
  | .nil,_,a,h => by simp [Prefix.items] at h
  | .node x v l r,yes,a,h => by
    simp only [Prefix.ok,Bool.and_eq_true] at yes
    simp only [Prefix.find]
    change a ∈ l.items++x::r.items at h
    rcases List.mem_append.mp h with left | right
    · exact (if_pos (bounds l yes.1.2 a left).2).trans (found l yes.1.2 a left)
    rcases List.mem_cons.mp right with rfl | right
    · simp
    · have le := (bounds r yes.2 a right).1
      rw [if_neg (by omega),if_pos (by omega)]
      exact found r yes.2 a right

theorem total_sub {xs ys : List Charge} (sub : xs.Sublist ys) : totalValue xs ≤ totalValue ys := by
  induction sub with
  | slnil => rfl
  | cons a _ ih => exact ih.trans (Nat.le_add_left _ _)
  | cons_cons a _ ih => exact Nat.add_le_add_left ih _
  
theorem prefixDigit {n lo hi i : Nat} (t : Prefix) (yes : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base) (k : Nat) :
    digit (t.read n k) i=totalValue (stamped i (before k t.items)) := by
  rw [prefixValue t yes]
  apply exactDigit n i _ idx
  · intro x hx
    exact mask x (List.mem_filter.mp hx).1
  · exact (total_sub List.filter_sublist).trans_lt small

theorem windowValue {n lo hi i l h : Nat} (t : Prefix) (yes : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base) (lim : l≤h) :
    digit (t.read n h) i-digit (t.read n l) i=totalValue (stamped i (window l h t.items)) := by
  rw [prefixDigit t yes idx mask small,prefixDigit t yes idx mask small,splitWindow l h i lim]
  omega
end BudgetWalk.Book



/-! The two fields of a range certificate give its precise number of entries and its additive cost. -/
namespace BudgetWalk.Book
open Lanes Prices Loss
def active (i l h : Nat) (t : Prefix) := stamped i (window l h t.items)
def reading (n i l h : Nat) (t : Prefix) := digit (t.read n h) i-digit (t.read n l) i
def chargeFee (x : Charge) := fee x.j x.p

theorem active_sub (i l h : Nat) (t : Prefix) : (active i l h t).Sublist t.items :=
  List.filter_sublist.trans List.filter_sublist

theorem membership {i l h : Nat} {t : Prefix} {x : Charge} :
    x ∈ active i l h t ↔ x ∈ t.items ∧ l≤x.p ∧ x.p<h ∧ x.mask.testBit (80*i)=true := by
  simp only [active,stamped,window,List.mem_filter,decide_eq_true_eq]; tauto

theorem fields {n lo hi i l h : Nat} {t : Prefix} (ok : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base)
    (count : t.items.length < radix) (costs : ∀ x ∈ t.items,x.value=token (chargeFee x)) (lim : l≤h) :
    reading n i l h t % radix=(active i l h t).length ∧
    reading n i l h t / radix=((active i l h t).map chargeFee).sum := by
  have size := (active_sub i l h t).length_le.trans_lt count
  have val := windowValue t ok idx mask small lim
  change reading n i l h t=totalValue (active i l h t) at val
  rw [splitToken _ chargeFee (fun x hx => costs x ((active_sub i l h t).subset hx))] at val
  rw [val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt size,Nat.add_mul_div_left _ _ (by decide : 0<radix),Nat.div_eq_of_lt size,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem covers_by_count {picks : List Nat} {xs : List Charge} (distinct : picks.Nodup)
    (cover : ∀ q ∈ picks,∃ x ∈ xs,x.p=q) (size : xs.length ≤ picks.length) :
    ∀ x ∈ xs,x.p ∈ picks := by
  have sub : picks.Subperm (xs.map Charge.p) := distinct.subperm (fun q h => by
    obtain ⟨x,hx,eq⟩ := cover _ h
    exact List.mem_map.mpr ⟨x,hx,eq⟩)
  obtain ⟨cs,perm,rest⟩ := sub
  have eqLen := perm.length_eq
  have equal : cs=xs.map Charge.p := rest.eq_of_length_le (by simpa using (show xs.length ≤ cs.length by omega))
  intro x hx
  rw [equal] at perm
  exact perm.mem_iff.mp (List.mem_map_of_mem hx)

end BudgetWalk.Book


/-! Every eligible true prime occurs in the certified price book with the required charge and successor. -/
namespace BudgetWalk.Market
open Mask Ambient Lanes Prices
def permits (tree : Book.Prefix) (m p w j i : ℕ) : Bool :=
  match tree.find p with
  | none => false
  | some a => a.p==p && a.w==w && a.i==i && a.j==j && (m &&& a.mask == m)

theorem permits_sound {tree : Book.Prefix} {m p w j i b : ℕ} (ok : permits tree m p w j i=true)
    (bit : m.testBit b=true) :
    ∃ x ∈ tree.items,x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=j ∧ x.mask.testBit b=true := by
  unfold permits at ok
  split at ok
  · contradiction
  · rename_i x found
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    have eq := congrArg (fun v : Nat => v.testBit b) ok.2
    simp only [Nat.testBit_and,bit,Bool.true_and] at eq
    exact ⟨x,Book.find_mem tree found,ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,eq⟩
def allowed (tree : Book.Prefix) (m p w j : ℕ) :=
  match tree.find p with
  | none => false
  | some a => a.p==p && a.w==w && (w <<< a.i)==p+1 && a.j==j && (m &&& a.mask == m)

theorem permits_of {tree : Book.Prefix} {m p w j i : ℕ} (wp : 0<w) (shape : p+1=2^i*w)
    (yes : allowed tree m p w j=true) : permits tree m p w j i=true := by
  unfold allowed at yes
  unfold permits
  cases result : tree.find p with
  | none => simp [result] at yes
  | some a =>
    simp only [result,Bool.and_eq_true,beq_iff_eq] at yes ⊢
    obtain ⟨⟨⟨⟨hp,hw⟩,pw⟩,hj⟩,mask⟩ := yes
    have eq : 2^a.i*w=2^i*w := by simpa [Nat.shiftLeft_eq,Nat.mul_comm] using pw.trans shape
    have identical := Nat.eq_of_mul_eq_mul_right wp eq
    have ex := congrArg Nat.log2 identical
    simp only [Nat.log2_two_pow] at ex
    exact ⟨⟨⟨⟨hp,hw⟩,ex⟩,hj⟩,mask⟩
def rowOK (pool : ℕ → RowData) (tree : Book.Prefix) (low : ℕ) (levels : Levels)
    (w m n : ℕ) : Bool :=
  let r := pool w
  let H := levels.cap m
  (r.w==w) && decide (H < 2^(r.k+1)*w) && r.hits.all fun z =>
    let p := hitPrime z
    decide (p<low ∨ H≤p ∨ (p≤547 ∧ p∈fixed)) || allowed tree m p w (hitJump z)

theorem rowOK_sound {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true)
    {tree : Book.Prefix} {low w m n i p : ℕ} {levels : Levels}
    (ip : 1 ≤ i) (eq : p+1=2^i*w) (pr : Nat.Prime p) (lo : low ≤ p)
    (hi : p < levels.cap m) (nf : p ∉ fixed) (ok : rowOK pool tree low levels w m n = true) :
    permits tree m p w (jump p) i = true := by
  simp only [rowOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨tag,cap⟩,hits⟩ := ok
  obtain ⟨j,rfl⟩ : ∃ j,i=j+1 := ⟨i-1,by omega⟩
  have small : j < (pool w).k := by
    by_contra! h
    have v := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : (pool w).k+1 ≤ j+1))
    omega
  have e : 2^j*(2*(pool w).w)-1=p := by rw [tag,←mul_assoc,←pow_succ,←eq]; omega
  have val := valid w
  simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at val
  have mem := verifyRow_sound (pool w).k (2*(pool w).w) (pool w).cert j small val.1 (e ▸ pr)
  rw [e] at mem
  obtain ⟨z,hz,hp⟩ := List.mem_map.mp mem
  have h := hits z hz
  have wp : 0 < w := by
    by_contra! h
    have hw : w=0 := by omega
    rw [hw,Nat.mul_zero] at eq
    omega
  apply permits_of wp eq
  simpa only [hp,val.2 z hz,not_lt.mpr lo,not_le.mpr hi,nf,and_false,or_self,decide_false,Bool.false_or] using h


theorem mask_cover {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true)
    {tree : Book.Prefix} {U O F : List ℕ} {w p i low start H b : ℕ} {levels : Levels} {tag : ℕ → ℕ}
    (hm : levels.sorted=true)
    (base : rowOK pool tree low levels 1 start 0 = true)
    (all : scan tag levels (rowOK pool tree low levels) U 1 start 0 = true)
    (sub : O ⊆ U) (nd : O.Nodup) (positive : ∀ q ∈ O,0<q) (sp : (w,F) ∈ splits O)
    (ip : 1 ≤ i) (eq : p+1=2^i*w) (pr : p.Prime) (lo : low≤p) (hi : p<H) (nf : p∉fixed)
    (limit : H ≤ levels.cap (fold tag start O)) (bitOn : (fold tag start O).testBit b=true) :
    ∃ x ∈ tree.items, x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=jump p ∧ x.mask.testBit b=true := by
  obtain ⟨S,hs,prod,len⟩ := Ambient.picked sp
  have su : S ⊆ U := fun q h => sub (hs.subset h)
  obtain ⟨V,perm,subV⟩ := (hs.nodup nd).subperm su
  have sv : V ⊆ O := fun q h => hs.subset (perm.mem_iff.mp h)
  have pc := levels.monotone hm (smaller tag start sv)
  have value : V.prod=w := perm.prod_eq.trans prod
  have two := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) ip)
  simp only [pow_one] at two
  have bound : 2*(1*V.prod) ≤ levels.cap (fold tag start V) := by rw [one_mul,value]; omega
  have ok := scan_sound tag levels _ hm subV 1 start 0 (fun q h => positive q (sv h)) base bound all
  have length : V.length=O.length-F.length := by have := perm.length_eq; omega
  simp only [one_mul,zero_add,value,length] at ok
  have hit := rowOK_sound valid ip eq pr lo (hi.trans_le (limit.trans pc)) nf ok
  obtain ⟨b0,bo⟩ := (bit tag b start O).mp bitOn
  have ba := (bit tag b start V).mpr ⟨b0, fun q h => bo q (sv h)⟩
  exact permits_sound hit ba

end BudgetWalk.Market



/-! Joint registration of the price book, the dyadic domain, and the per-state readouts. -/
namespace BudgetWalk.Mask
inductive Names where
  | nil
  | node (q mask : Nat) (left right : Names)
  deriving Lean.ToExpr

def Names.get (q : Nat) : Names → Nat
  | .nil => 0
  | .node p m l r => if q<p then l.get q else if p<q then r.get q else m

def Names.keys : Names → List Nat
  | .nil => []
  | .node p _ l r => l.keys++p::r.keys

theorem Names.present {q i : Nat} : ∀ ns : Names,(ns.get q).testBit i=true → q ∈ ns.keys
  | .nil,h => by simp [get] at h
  | .node p m l r,h => by
    simp only [get] at h
    simp only [keys,List.mem_append,List.mem_cons]
    split at h
    · exact Or.inl (l.present h)
    split at h
    · exact Or.inr (Or.inr (r.present h))
    · exact Or.inr (Or.inl (by omega))

theorem Names.covered (ns : Names) {m i : Nat} {O : List Nat} (h : (fold (fun q => ns.get q) m O).testBit i=true) :
    O ⊆ ns.keys := fun q hq => ns.present (((bit _ _ _ _).mp h).2 q hq)

end BudgetWalk.Mask

namespace BudgetWalk.Book.Sweep
open Lanes Prices
structure Event where
  stop : Nat
  lane : Nat
  amount : Nat

def cash (xs : List Charge) := (xs.map (fun x => x.mask*x.value)).sum
def price (k : Nat) (xs : List Charge) := cash (xs.filter (fun a => a.p<k))
def strict {α : Type} (v : Nat) (f : Nat → α) : α :=
  match v with
  | 0 => f 0
  | n+1 => f (n+1)
theorem strict_eq {α : Type} (v : Nat) (f : Nat → α) : strict v f=f v := by cases v <;> rfl

def test (e : Event) (low acc : Nat) := decide (low≤e.stop) && e.amount==digit acc e.lane

def check (query : Nat → Event) : Nat → List Nat → List Charge → Nat → Nat → Bool
  | _,[],_,_,_ => true
  | 0,_::_,_,_,_ => false
  | k+1,i::is,[],low,acc => test (query i) low acc && check query k is [] low acc
  | k+1,i::is,a::as,low,acc =>
    if (query i).stop≤a.p then
      test (query i) low acc && check query k is (a::as) low acc
    else strict (acc+a.mask*a.value) (fun cost => check query k (i::is) as (max low (a.p+1)) cost)

theorem correct (query : Nat → Event) : ∀ fuel ids xs low acc,
    xs.Pairwise (fun a b => a.p≤b.p) → check query fuel ids xs low acc=true →
    ∀ i∈ids,low≤(query i).stop ∧ (query i).amount=digit (acc+price (query i).stop xs) (query i).lane := by
  intro fuel
  induction fuel with
  | zero =>
    intro ids xs low acc _ yes i mem
    cases ids with
    | nil => simp at mem
    | cons j js => simp [check] at yes
  | succ fuel ih =>
    intro ids xs low acc order yes i mem
    cases ids with
    | nil => simp at mem
    | cons j js =>
      cases xs with
      | nil =>
        simp only [check,Bool.and_eq_true] at yes
        rcases List.mem_cons.mp mem with rfl | tail
        · simpa [test,price,cash] using yes.1
        · exact ih _ _ low acc (by simp) yes.2 i tail
      | cons a as =>
        obtain ⟨first,sorted⟩ := List.pairwise_cons.mp order
        simp only [check,strict_eq] at yes
        split at yes
        · rename_i small
          simp only [Bool.and_eq_true] at yes
          obtain ⟨passed,next⟩ := yes
          rcases List.mem_cons.mp mem with rfl | tail
          · have empty : ((a::as).filter (fun x => x.p < (query i).stop))=[] := List.filter_eq_nil_iff.mpr (by
              intro x hx
              have lb : a.p≤x.p := (List.mem_cons.mp hx).elim (fun eq => eq ▸ le_rfl) (first _)
              simp [not_lt.mpr (small.trans lb)])
            simpa [price,empty,cash,test] using passed
          · exact ih _ _ low acc order next i tail
        · have h := ih _ _ (max low (a.p+1)) (acc+a.mask*a.value) sorted yes i mem
          have lt : a.p<(query i).stop := by have := h.1; omega
          have pl : price (query i).stop (a::as)=a.mask*a.value+price (query i).stop as := by
            simp [price,cash,List.filter_cons,lt]
          -- The lower end of the current scan interval is itself checked against the next atom.
          exact ⟨by omega,by simpa only [pl,Nat.add_assoc] using h.2⟩
end BudgetWalk.Book.Sweep

namespace BudgetWalk.Book.Sweep
open Lanes
structure Packet where
  cuts : Nat
  amounts : Nat
  order : List Nat
  deriving Lean.ToExpr

def slot (z i : Nat) := (z >>> (96*i)) % (2^96)
def Packet.query (t : Packet) (i : Nat) : Event := ⟨slot t.cuts i,i/3,slot t.amounts i⟩
def marks : List Nat → Nat
  | [] => 0
  | i::is => (2^i) ||| marks is

theorem marked {i : Nat} : ∀ ids : List Nat,(marks ids).testBit i=true → i∈ids
  | [],h => by simp [marks] at h
  | j::js,h => by
    simp only [marks,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with eq | h
    · simp_all
    · exact List.mem_cons_of_mem _ (marked js h)

def Packet.ok (p : Packet) (n : Nat) (xs : List Charge) : Bool :=
  let seen := marks p.order
  (List.range (3*n)).all (fun i => seen.testBit i) &&
    check p.query (p.order.length+xs.length+1) p.order xs 0 0

theorem Packet.sound {p : Packet} {n : Nat} {xs : List Charge}
    (sorted : xs.Pairwise (fun a b => a.p≤b.p)) (ok : p.ok n xs=true) {i : Nat} (hi : i<3*n) :
    slot p.amounts i = Lanes.digit (price (slot p.cuts i) xs) (i/3) := by
  simp only [Packet.ok,Bool.and_eq_true,List.all_eq_true] at ok
  have mem := marked p.order (ok.1 i (List.mem_range.mpr hi))
  simpa [Packet.query] using (correct _ _ _ _ _ _ sorted ok.2 i mem).2
end BudgetWalk.Book.Sweep

namespace BudgetWalk.Market.LinearBoard

def rising (a : Nat) : List Nat → Bool
  | [] => true
  | b::bs => decide (a≤b) && rising b bs
theorem ascending (a : Nat) : ∀ xs,rising a xs=true → (a::xs).Pairwise (·≤·)
  | [],_ => by simp
  | b::bs,h => by
    simp only [rising,Bool.and_eq_true,decide_eq_true_eq] at h
    have tail := ascending b bs h.2
    apply List.pairwise_cons.mpr
    refine ⟨?_,tail⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp tail).1 x rest)
def sorted (xs : List Nat) := rising 0 xs
theorem sound {xs : List Nat} (h : sorted xs=true) : xs.Pairwise (·≤·) := (List.pairwise_cons.mp (ascending 0 xs h)).2
end BudgetWalk.Market.LinearBoard

namespace BudgetWalk.Market
open Ambient Mask Lanes Prices Book

structure Board where
  reserves : List ℕ
  low : ℕ
  levels : Levels
  tags : Names
  start : ℕ
  n : ℕ
  top : ℕ
  book : Book.Prefix
  packet : Sweep.Packet
  deriving Lean.ToExpr

def eligible (mask : ℕ) (x : Charge) := decide (2≤x.p) &&
  (x.mask &&& mask == x.mask) && (x.value == token (chargeFee x))

def boardOK (pool : ℕ → RowData) (t : Board) : Bool := (t.start==basis t.n) && (
  t.packet.ok t.n t.book.items && t.levels.sorted && (
  let test := rowOK pool t.book t.low t.levels
  (t.tags.keys == t.reserves) && LinearBoard.sorted t.reserves && t.book.ok t.n 0 t.top &&
    t.book.items.all (eligible t.start) && decide (totalValue t.book.items < base ∧ t.book.items.length < radix) &&
    test 1 t.start 0 && fast (fun q => t.tags.get q) t.levels test t.reserves 1 t.start 0 (t.levels.cap t.start)))

structure BoardSound (t : Board) : Prop where
  packet : t.packet.ok t.n t.book.items=true
  names : t.tags.keys=t.reserves
  ok : t.book.ok t.n 0 t.top=true
  costs : ∀ x ∈ t.book.items,2≤x.p ∧ x.mask &&& basis t.n=x.mask ∧ x.value=token (chargeFee x)
  limits : totalValue t.book.items < base ∧ t.book.items.length < radix
  cover : ∀ {O F : List ℕ} {w p i b H : ℕ}, O.Nodup → O ⊆ t.reserves → (∀q ∈ O,0<q) →
    (w,F) ∈ splits O → 1 ≤ i → p+1=2^i*w → p.Prime → t.low≤p → p<H → p∉fixed →
    H ≤ t.levels.cap (fold (fun q => t.tags.get q) t.start O) →
    (fold (fun q => t.tags.get q) t.start O).testBit (80*b)=true →
    ∃ x ∈ t.book.items,x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=jump p ∧ x.mask.testBit (80*b)=true

theorem audit {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true) (t : Board) (ok : boardOK pool t=true) :
    BoardSound t := by
  simp only [boardOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨initial,ok⟩ := ok
  obtain ⟨⟨packet,hm⟩,⟨⟨⟨⟨⟨⟨names,sorted⟩,book⟩,items⟩,size⟩,first⟩,all⟩⟩ := ok
  have sorted := LinearBoard.sound sorted
  rw [fast_eq _ _ _ hm _ _ _ _ sorted] at all
  refine ⟨packet,beq_iff_eq.mp names,book,?_,size,?_⟩
  · intro x hx
    specialize items x hx
    simp only [eligible,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at items
    rw [beq_iff_eq.mp initial] at items
    exact ⟨items.1.1,items.1.2,items.2⟩
  · intro O F w p i b H nd sub pos sp ip eq pr lo hi nf lim bit
    exact mask_cover valid hm first all sub nd pos sp ip eq pr lo hi nf lim bit

def lookupPrice (b : Board) (i kind k : Nat) :=
  let id := 3*i+kind
  if Sweep.slot b.packet.cuts id=k then Sweep.slot b.packet.amounts id else digit (b.book.read b.n k) i

theorem lookup_eq {b : Board} (ok : BoardSound b) {i kind k : Nat} (idx : i<b.n) (ty : kind<3) :
    lookupPrice b i kind k=digit (b.book.read b.n k) i := by
  simp only [lookupPrice]
  split
  · rename_i matchCut
    have h := Sweep.Packet.sound (price_order _ ok.ok) ok.packet (i:=3*i+kind) (by omega)
    rw [matchCut,show (3*i+kind)/3=i by omega] at h
    exact h
  · rfl
def rangePrice (b : Board) (i u v l h : Nat) := lookupPrice b i v h-lookupPrice b i u l
theorem range_eq {b : Board} (ok : BoardSound b) {i u v l h : Nat} (idx : i<b.n) (hu : u<3) (hv : v<3) :
    rangePrice b i u v l h=reading b.n i l h b.book := by
  simp only [rangePrice,lookup_eq ok idx hu,lookup_eq ok idx hv,reading]

theorem read_fields {t : Board} (s : BoardSound t) {i l h : ℕ} (idx : i<t.n) (lim : l≤h) :
    reading t.n i l h t.book % radix=(active i l h t.book).length ∧
    reading t.n i l h t.book / radix=((active i l h t.book).map chargeFee).sum :=
  fields s.ok idx (fun _ hx => (s.costs _ hx).2.1) s.limits.1 s.limits.2 (fun _ hx => (s.costs _ hx).2.2) lim

end BudgetWalk.Market



/-! The least prime lies below the certified cutoff and has an explicitly checked successor. -/
namespace BudgetWalk.Market
open Mask Ambient Lanes Prices Book Loss

structure Claim where
  b : ℕ
  cutoff : ℕ
  exactProduct : Bool
  picks : List ℕ
  deriving Lean.ToExpr

def fails (board : Board) (c : Claim) (A B H n : ℕ) : Bool :=
  let V := c.cutoff
  if c.exactProduct then
    let xs := active c.b V H board.book
    xs.all (fun x => x.j==jump x.p) && decide (((2^256+1)*B*(H+1)^(n+1))*(xs.map (fun x => x.j*(x.p+1))).prod <
      (2^256*A*(H-1)^n*(H-3))*(xs.map (fun x => x.j*x.p-1)).prod)
  else decide (scale*((2^256+1)*B)+(2^256*A)*(bigFee n H+rangePrice board c.b 1 2 V H / radix)<scale*(2^256*A))

theorem fails_sound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {board : Board} {c : Claim}
    (s : Feasible R O N A B) (ok : BoardSound board) (high : 5≤H) (idx : c.b<board.n)
    (low : c.cutoff≤H) (run : fails board c A B H O.length=true)
    (cover : ∀ q ∈ R,q<H → (∀ r ∈ R, ¬r ∣ q+1) → ∃ x ∈ active c.b c.cutoff H board.book,x.p=q ∧ x.j=jump q) : False := by
  let xs := active c.b c.cutoff H board.book
  let qs := xs.map Charge.p
  have lift : ∀ q ∈ R,q<H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs := fun q h hh hr =>
    by
      obtain ⟨x,hx,eq,_⟩ := cover q h hh hr
      exact List.mem_map.mpr ⟨x,hx,eq⟩
  have cost (x : Charge) (hx : x ∈ xs) := ok.costs x ((active_sub _ _ _ _).subset hx)
  have cp : ∀ q ∈ qs,2≤q := by
    intro q h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact (cost _ hx).1
  simp only [fails,range_eq ok idx (by decide : 1<3) (by decide : 2<3)] at run
  split at run
  · simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at run
    have actual : ∀ x∈xs,x.j=jump x.p := run.1
    have reach := reach_numbers s high qs cp lift
    have eq₁ : xs.map (fun x => x.j*x.p-1) = qs.map (fun q => jump q*q-1) := by
      simp only [qs,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by rw [actual x hx])
    have eq₂ : xs.map (fun x => x.j*(x.p+1)) = qs.map (fun q => jump q*(q+1)) := by
      simp only [qs,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by rw [actual x hx])
    exact (not_lt_of_ge reach) (eq₁ ▸ eq₂ ▸ of_decide_eq_true run.2)
  · let ys := xs.filter (fun x => x.j=jump x.p)
    let ps := ys.map Charge.p
    have reach := additive s high ps (by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact (cost _ (List.mem_filter.mp hx).1).1) (by
      intro q h hh hr
      obtain ⟨x,hx,ep,ej⟩ := cover q h hh hr
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simpa [ep] using ej⟩,ep⟩)
    have eqs : ys.map chargeFee = ps.map (fun p => fee (jump p) p) := by
      simp only [ps,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by simp only [chargeFee,of_decide_eq_true (List.mem_filter.mp hx).2])
    have sub : (ys.map chargeFee).sum ≤ (xs.map chargeFee).sum :=
      ((List.filter_sublist (l:=xs)).map chargeFee).sum_le_sum (by simp)
    have fees := (read_fields ok idx low).2
    change reading board.n c.b c.cutoff H board.book / radix = (xs.map chargeFee).sum at fees
    rw [eqs,←fees] at sub
    exact (not_lt_of_ge (reach.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left sub _)) _))) (of_decide_eq_true run)


def pickedOK (board : Board) (c : Claim) (L t : ℕ) (O : List ℕ)
    (next : ℕ → ℕ → List ℕ → Bool) (p : ℕ) : Bool :=
  match board.book.find p with
  | none => false
  | some x => decide (L≤x.p ∧ x.p<c.cutoff ∧ x.p=p) && x.mask.testBit (80*c.b) &&
      next (p+1) (t+x.i) (p::(remains O x.w).reverse)

end BudgetWalk.Market
namespace BudgetWalk.Market
open Ambient Mask Book Lanes Prices Loss
structure Trace where
  key : Key
  low : Nat
  high : Nat
  v : Nat
  exactFlag : Bool
  picks : List Nat

def names (a : Array (Nat × Nat)) : Nat → Nat → Nat → Names
  | 0,_,_ => .nil
  | k+1,l,h => if h≤l then .nil else
    let mid := (l+h)/2
    let (q,m) := a[mid]?.getD (0,0)
    .node q m (names a k l mid) (names a k (mid+1) h)

def priceTree (a : Array Charge) : Nat → Nat → Nat → Book.Prefix
  | 0,_,_ => .nil
  | k+1,l,h => if h≤l then .nil else
    let mid := (l+h)/2
    let x := a[mid]?.getD ⟨0,0,0,0,0,0⟩
    let left := priceTree a k l mid
    let right := priceTree a k (mid+1) h
    .node x 0 left right

def packet (states : List Trace) (entries : Array Charge) : Sweep.Packet := Id.run do
  let cuts := (states.flatMap (fun a => [a.low,a.v,a.high])).toArray
  let ids := (Array.range cuts.size).qsort (fun i j => cuts[i]!<cuts[j]!)
  let mut amounts := Array.replicate cuts.size 0
  let mut pos := 0
  let mut acc := 0
  for id in ids do
    while pos < entries.size do
      let a := entries[pos]?.getD ⟨0,0,0,0,0,0⟩
      if cuts[id]!≤a.p then break
      acc := acc+a.mask*a.value
      pos := pos+1
    amounts := amounts.set! id (digit acc (id/3))
  let pack := fun (a : Array Nat) => a.foldr (fun x z => x+(z <<< 96)) 0
  return ⟨pack cuts,pack amounts,ids.toList⟩

def make (pool : ℕ → RowData) (states : List Trace) : Board := Id.run do
  let mut tags : Std.HashMap Nat Nat := {}
  let mut used : Std.HashMap Nat Nat := {}
  let mut mark := 1
  let mut start := 0
  let mut caps : Array (Nat × Nat) := #[(0,0)]
  let mut low := (states.head?.map Trace.low).getD 0
  for a in states do
    for q in a.key.O do tags := tags.insert q (tags.getD q 0 ||| mark)
    caps := caps.push (mark,a.high)
    start := start ||| mark
    mark := mark <<< 80
    low := min low a.low
    if 0<a.high then
      for (w,_) in products a.high a.key.O do used := used.insert w a.high
  let qs := (tags.toList.mergeSort (fun a b => a.1≤b.1)).toArray
  let mut atoms : List Charge := []
  for (w,H) in used.toList do
    let m := qs.foldl (fun v qm => if w%qm.1==0 then v &&& qm.2 else v) start
    for z in (pool w).hits do
      let p := hitPrime z
      if low≤p ∧ p<H ∧ (547<p ∨ p∉fixed) then
        let j := hitJump z
        atoms := ⟨p,m,token (fee j p),w,j,((p+1)/w).log2⟩::atoms
  let entries := (atoms.mergeSort (fun a b => a.p≤b.p)).toArray
  return ⟨qs.toList.map Prod.fst,low,highTree caps (caps.size.log2+3) 0 caps.size,
    names qs (qs.size.log2+3) 0 qs.size,start,states.length,entries.foldl (fun v x => max v (x.p+1)) 1,
    priceTree entries (entries.size.log2+3) 0 entries.size,packet states entries⟩

end BudgetWalk.Market

/-! An odd prime can fund the successors of at most one remaining support prime. -/
namespace BudgetWalk
theorem oneUse {R : Finset ℕ} {O : List ℕ} {N A B : ℕ} (s : Feasible R O N A B)
    {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (pr : r.Prime) (odd : r≠2)
    (dp : r ∣ p+1) (dq : r ∣ q+1) : p=q := by
  classical
  let F := O.toFinset
  have ids : (∏ z ∈ F,z)=O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  obtain ⟨a,ledger⟩ := s.ledger
  rw [←ids] at ledger
  have ps : ∀ z ∈ R ∪ F,z.Prime := fun z h =>
    (Finset.mem_union.mp h).elim (fun h => (s.primes z h).1) (fun h => s.reserves z (List.mem_toFinset.mp h))
  have separate : Disjoint R F := Finset.disjoint_left.mpr (fun z hR hF => s.free z (List.mem_toFinset.mp hF) hR)
  have budget := factorBudget ps separate ledger pr odd
  have dp' : 1 ≤ (p+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dp
  have dq' : 1 ≤ (q+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dq
  by_contra ne
  have sub : ({p,q}:Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ => (z+1).factorization r) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair ne] at le
  split at budget <;> omega
end BudgetWalk


/-! Distinct proposed rebates each certify a different charge which cannot belong to the actual ledger. -/
namespace BudgetWalk.Market.Rebate
open Book Prices Lanes Loss
structure Pair where
  reserve : ℕ
  x : ℕ
  y : ℕ
  saving : ℕ
  deriving Lean.ToExpr
def ends (d : Pair) := [d.x,d.y]
def coins (ds : List Pair) := (ds.map Pair.saving).sum

theorem select (xs : List Charge) : ∀ ds : List Pair,(ds.flatMap ends).Nodup →
    (∀ d∈ds,∃ a∈xs,a.p∈ends d ∧ d.saving≤chargeFee a) →
    ∃ taken : List Charge,taken.Nodup ∧ taken⊆xs ∧ (∀ a∈taken,a.p∈ds.flatMap ends) ∧
      coins ds ≤ (taken.map chargeFee).sum
  | [],_,_ => ⟨[],by simp [coins]⟩
  | d::ds,nd,h => by
    simp only [List.flatMap_cons,List.nodup_append] at nd
    obtain ⟨a,mem,tag,gain⟩ := h d (by simp)
    obtain ⟨taken,uniq,sub,known,amt⟩ := select xs ds nd.2.1 (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have fresh : a∉taken := fun ha => nd.2.2 _ tag _ (known _ ha) rfl
    refine ⟨a::taken,List.nodup_cons.mpr ⟨fresh,uniq⟩,List.cons_subset.mpr ⟨mem,sub⟩,?_,?_⟩
    · intro b hb
      simp only [List.flatMap_cons,List.mem_append]
      exact (List.mem_cons.mp hb).elim (fun eq => Or.inl (eq ▸ tag)) (fun h => Or.inr (known _ h))
    · exact Nat.add_le_add gain amt

theorem discount (xs : List Charge) (ds : List Pair) (nd : (ds.flatMap ends).Nodup)
    (given : ∀ d∈ds,∃ a∈xs,a.p∈ends d ∧ d.saving≤chargeFee a) : coins ds ≤ (xs.map chargeFee).sum := by
  obtain ⟨taken,uniq,sub,_,amt⟩ := select xs ds nd given
  obtain ⟨zs,perm,sublist⟩ := uniq.subperm sub
  have le : (zs.map chargeFee).sum ≤ (xs.map chargeFee).sum := (sublist.map _).sum_le_sum (by simp)
  rw [(perm.map chargeFee).sum_eq] at le
  exact amt.trans le

def entry (b : Board) (c : Claim) (H p n : ℕ) :=
  match b.book.find p with
  | none => false
  | some x => decide (x.p=p ∧ c.cutoff≤p ∧ p<H ∧ n≤chargeFee x) && x.mask.testBit (80*c.b)

theorem member {b : Board} {c : Claim} {H p n : ℕ} (yes : entry b c H p n=true) :
    ∃ x∈active c.b c.cutoff H b.book,x.p=p ∧ n≤chargeFee x := by
  unfold entry at yes
  split at yes
  · contradiction
  · rename_i x e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨⟨eq,lo,hi,amt⟩,bit⟩ := yes
    exact ⟨x,membership.mpr ⟨find_mem _ e,eq ▸ lo,eq ▸ hi,bit⟩,eq,amt⟩

def good (b : Board) (c : Claim) (H : ℕ) (O : List ℕ) (d : Pair) :=
  decide (d.x≠d.y ∧ d.reserve∈O ∧ d.reserve≠2 ∧ d.reserve∣d.x+1 ∧ d.reserve∣d.y+1) &&
  entry b c H d.x d.saving && entry b c H d.y d.saving

theorem missing {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {b : Board} {c : Claim} {d : Pair}
    (s : Feasible R O N A B) (h : good b c H O d=true) :
    ∃ a∈active c.b c.cutoff H b.book,a.p∉R ∧ a.p∈ends d ∧ d.saving≤chargeFee a := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ne,rm,odd,rx,ry⟩,ex⟩,ey⟩ := h
  by_cases x : d.x∈R
  · obtain ⟨a,mem,ea,amt⟩ := member ey
    exact ⟨a,mem,ea ▸ (fun hy => ne (oneUse s x hy (s.reserves _ rm) odd rx ry)),by simp [ends,ea],amt⟩
  · obtain ⟨a,mem,ea,amt⟩ := member ex
    exact ⟨a,mem,ea ▸ x,by simp [ends,ea],amt⟩
end BudgetWalk.Market.Rebate


/-! A packed window includes every small actual root. Incompatible pairs lower its available total. -/
namespace BudgetWalk.Market.Rebate
open Book Prices Lanes Loss

theorem splitCost (f : Charge → Bool) : ∀ xs : List Charge,
    ((xs.filter f).map chargeFee).sum + ((xs.filter (fun a => !(f a))).map chargeFee).sum =
      (xs.map chargeFee).sum
  | [] => by simp
  | a::xs => by
    cases h : f a <;> simp [List.filter_cons,h,←splitCost f xs,Nat.add_left_comm,Nat.add_assoc]

def discounted (b : Board) (c : Claim) (ds : List Pair) (A B H : ℕ) (O : List ℕ) :=
  if ds.isEmpty then fails b c A B H O.length else
    decide (scale*((2^256+1)*B)+(2^256*A)*(bigFee O.length H+(rangePrice b c.b 1 2 c.cutoff H/radix-coins ds))
      < scale*(2^256*A)) &&
    decide ((ds.flatMap ends).Nodup) && ds.all (good b c H O)

theorem discounted_sound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {b : Board} {c : Claim} {ds : List Pair}
    (s : Feasible R O N A B) (ok : BoardSound b) (hi : 5≤H) (idx : c.b<b.n) (lo : c.cutoff≤H)
    (yes : discounted b c ds A B H O=true)
    (cover : ∀ q∈R,q<H → (∀ r∈R,¬r∣q+1) → ∃ x∈active c.b c.cutoff H b.book,x.p=q ∧ x.j=jump q) : False := by
  classical
  simp only [discounted,range_eq ok idx (by decide : 1<3) (by decide : 2<3)] at yes
  split at yes
  · exact fails_sound s ok hi idx lo yes cover
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
    obtain ⟨⟨fail,nd⟩,pairs⟩ := yes
    let xs := active c.b c.cutoff H b.book
    let f : Charge → Bool := fun x => decide (x.p∈R ∧ x.j=jump x.p)
    let ys := xs.filter f
    let ps := ys.map Charge.p
    have reach := additive s hi ps (by
      intro q h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact (ok.costs _ ((active_sub _ _ _ _).subset (List.mem_filter.mp hx).1)).1) (by
      intro q h hh root
      obtain ⟨x,hx,eq,ej⟩ := cover q h hh root
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simp [f,eq,h,ej]⟩,eq⟩)
    have amounts : (ys.map chargeFee) = ps.map (fun q => fee (jump q) q) := by
      simp only [ps,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro x hx
      exact congrArg (fun j => fee j x.p) (of_decide_eq_true (List.mem_filter.mp hx).2 : x.p∈R ∧ x.j=jump x.p).2
    have back := discount (xs.filter (fun x => !(f x))) ds nd (by
      intro d hd
      obtain ⟨a,mem,absent,ends,gain⟩ := missing s (pairs _ hd)
      exact ⟨a,List.mem_filter.mpr ⟨mem,by simp [f,absent]⟩,ends,gain⟩)
    have split := splitCost f xs
    have total := (read_fields ok idx lo).2
    change reading b.n c.b c.cutoff H b.book/radix=(xs.map chargeFee).sum at total
    have budget : (ys.map chargeFee).sum ≤ reading b.n c.b c.cutoff H b.book/radix-coins ds := by
      dsimp only [ys]
      omega
    rw [←amounts] at reach
    exact (not_lt_of_ge (reach.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left budget _)) _))) fail
end BudgetWalk.Market.Rebate

/-! Least-prime closure using either ordinary range prices or exclusive bills. -/
namespace BudgetWalk.Market.Rebate
open Mask Ambient Lanes Prices Book Loss
def accepts (board : Board) (c : Claim) (bs : List Pair) (next : ℕ → ℕ → List ℕ → Bool) (N t : ℕ) (O : List ℕ) : Bool :=
  let A := 3*O.prod
  let B := 2^t
  let U := BudgetWalk.cutoff A B O.length
  let L := max N (B/(A-B)+1)
  let H := 8*U
  let m := fold (fun q => board.tags.get q) board.start O
  decide (B*(2^256+1)<A*2^256) && (decide (U≤L) ||
    (decide (c.b<board.n ∧ board.low≤L ∧ H≤board.levels.cap m ∧ L≤c.cutoff ∧ c.cutoff≤U) &&
    m.testBit (80*c.b) && (decide (U≤c.cutoff) || discounted board c bs A B H O) &&
    decide (c.picks.Nodup ∧ rangePrice board c.b 0 1 L c.cutoff % radix ≤ c.picks.length) &&
    c.picks.all (pickedOK board c L t O next)))

theorem accepts_sound {board : Board} (ok : BoardSound board) (c : Claim) (bs : List Pair) (next : ℕ → ℕ → List ℕ → Bool)
    (children : ∀ N t O,next N t O=true → Dead N t O) {N t : ℕ} {O : List ℕ}
    (res : accepts board c bs next N t O=true) : Dead N t O := by
  intro R s
  let A := 3*O.prod
  let B := 2^t
  let U := BudgetWalk.cutoff A B O.length
  let L := max N (B/(A-B)+1)
  let H := 8*U
  let V := c.cutoff
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at res
  obtain ⟨margin,run⟩ := res
  obtain ⟨z,hz,zU⟩ := ratio_bound s (cutoff_valid A B O.length margin)
  let p := R.min' ⟨z,hz⟩
  have hp : p ∈ R := R.min'_mem _
  have least : ∀ q ∈ R,p ≤ q := fun q hq => R.min'_le q hq
  have hi : p<U := (least z hz).trans_lt zU
  have lb : ∀ q ∈ R,L ≤ q := fun q hq => max_le (s.floor q hq) (within s hq)
  obtain ⟨⟨⟨⟨bounds,bit⟩,short⟩,nums⟩,tested⟩ := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
  obtain ⟨idx,lo,limit,lv,vu⟩ := bounds
  rw [range_eq ok idx (by decide : 0<3) (by decide : 1<3)] at nums
  have u4 : 4≤U := Nat.le_add_right 4 _
  have uH : U≤H := by dsimp only [H]; omega
  have high : 5≤H := by dsimp only [H]; omega
  have sub : O ⊆ board.reserves := ok.names ▸ board.tags.covered bit
  have lookup {q w i : ℕ} {F : List ℕ} (hq : q ∈ R) (hh : q<H)
      (sp : (w,F) ∈ splits O) (ip : 1 ≤ i) (eq : q+1=2^i*w) :=
    ok.cover s.distinct sub (fun q h => (s.reserves q h).pos) sp ip eq (s.primes q hq).1
      (lo.trans (lb q hq)) hh (fun h => s.absent q h hq) limit bit
  have pv : p<V := by
    rcases short with done | fail
    · exact hi.trans_le done
    · by_contra! beyond
      apply discounted_sound s ok high idx (vu.trans uH) fail
      intro q hq hh root
      obtain ⟨i,w,F,ip,sp,eq⟩ := shape_no_internal s hq root
      obtain ⟨x,hx,e,_,_,ej,on⟩ := lookup hq hh sp ip eq
      exact ⟨x,membership.mpr ⟨hx,e ▸ beyond.trans (least q hq),e ▸ hh,on⟩,e,ej⟩
  obtain ⟨i,w,F,ip,sp,eq⟩ := least_shape s hp least
  obtain ⟨x,hx,ep,ew,ei,_,on⟩ := lookup hp (hi.trans_le uH) sp ip eq
  have hx' : x ∈ active c.b L V board.book := membership.mpr ⟨hx,ep ▸ lb p hp,ep ▸ pv,on⟩
  have inWindow {q : ℕ} (hq : q ∈ c.picks) : ∃ a ∈ active c.b L V board.book,a.p=q := by
    have valid := tested q hq
    simp only [pickedOK] at valid
    split at valid
    · contradiction
    · rename_i a found
      simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
      exact ⟨a,membership.mpr ⟨find_mem _ found,valid.1.1.1,valid.1.1.2.1,valid.1.2⟩,valid.1.1.2.2⟩
  have size := (read_fields ok idx lv).1
  have mem := covers_by_count nums.1 (fun q hq => inWindow hq) (size ▸ nums.2) x hx'
  have yes := tested p (ep ▸ mem)
  have found := Book.found _ ok.ok x hx
  rw [ep] at found
  simp only [pickedOK,found,Bool.and_eq_true,ew,ei] at yes
  have wp : 0<w := by
    by_contra! fail
    have zero : w=0 := by omega
    rw [zero,Nat.mul_zero] at eq
    omega
  have log : ((p+1)/w).log2=i := by rw [eq,Nat.mul_div_cancel _ wp,Nat.log2_two_pow]
  have after := next_dyadic s hp least sp eq
  rw [log] at after
  rw [rest s.reserves s.distinct sp] at yes
  exact children _ _ _ yes.2 _ after

end BudgetWalk.Market.Rebate


/-! Check small groups independently and compose their actual H4 closures. -/
namespace BudgetWalk.Market.Rebate
open Ambient

inductive Routes where
  | nil
  | node (floor : ℕ) (c : Claim) (bs : List Pair) (kids siblings : Routes)
  deriving Lean.ToExpr

def follow (b : Board) (out : ℕ → ℕ → List ℕ → Bool) : Routes → ℕ → ℕ → List ℕ → Bool
  | .nil,_,_,_ => false
  | .node f c bs kids rest,N,t,O =>
    if f=N then accepts b c bs (fun n u os => follow b out kids n u os || out n u os) N t O
    else follow b out rest N t O

theorem follow_sound (b : Board) (ok : BoardSound b) (out : ℕ → ℕ → List ℕ → Bool)
    (closed : ∀ N t O,out N t O=true → Dead N t O) :
    ∀ ns N t O,follow b out ns N t O=true → Dead N t O
  | .nil,_,_,_,h => by simp [follow] at h
  | .node f c bs kids rest,N,t,O,h => by
    simp only [follow] at h
    split at h
    · apply accepts_sound ok c bs _ _ h
      intro n u os next
      simp only [Bool.or_eq_true] at next
      rcases next with inner | outer
      · exact follow_sound b ok out closed kids n u os inner
      · exact closed n u os outer
    · exact follow_sound b ok out closed rest N t O h

inductive Parts where
  | nil
  | group (k : Key) (b : Board) (nodes : Routes) (children siblings : Parts)
  deriving Lean.ToExpr

def hasRoot (N t : ℕ) (O : List ℕ) : Parts → Bool
  | .nil => false
  | .group k _ _ _ rest => (k.N==N && k.t==t && k.O==O) || hasRoot N t O rest

def checkPart (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (k : Key) (b : Board) (ns : Routes) (kids : Parts) :=
  boardOK pool b && follow b (fun N t O => hasRoot N t O kids || cut N t O) ns k.N k.t k.O

inductive Checked (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : Parts → Prop where
  | nil : Checked pool cut .nil
  | group {k b ns kids siblings} : checkPart pool cut k b ns kids = true →
    Checked pool cut kids → Checked pool cut siblings → Checked pool cut (.group k b ns kids siblings)

theorem close (pool : ℕ → RowData) (valid : ∀ w,(pool w).valid=true)
    (cut : ℕ → ℕ → List ℕ → Bool) (ext : ∀ N t O,cut N t O=true → Dead N t O)
    {parts : Parts} (ok : Checked pool cut parts) : ∀ N t O,hasRoot N t O parts=true → Dead N t O := by
  induction ok with
  | nil => intro N t O h; simp [hasRoot] at h
  | @group k b ns kids siblings run _ _ ihc ihs =>
    intro N t O h
    simp only [hasRoot,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    simp only [checkPart,Bool.and_eq_true] at run
    rcases h with ⟨⟨rfl,rfl⟩,rfl⟩ | tail
    · apply follow_sound b (audit valid b run.1) _ _ ns _ _ _ run.2
      intro N t O yes
      rw [Bool.or_eq_true] at yes
      exact yes.elim (ihc N t O) (ext N t O)
    · exact ihs _ _ _ tail

end BudgetWalk.Market.Rebate


/-! Generate numerical price and adjacency data. The subsequent kernel check verifies both independently. -/
namespace BudgetWalk.Market.Rebate
open Ambient Mask Book Lanes Prices Loss
structure Trace where
  key : Key
  low : Nat
  high : Nat
  v : Nat
  exactFlag : Bool
  bills : List Pair
  picks : List Nat

inductive TreeTrace where
  | node (row : Trace) (kids : List TreeTrace)

def options (O : List Nat) (ps : List Entry) : List Pair := Id.run do
  let mut out := []
  for x in ps do
    for y in ps do
      if x.p < y.p then
        let g := Nat.gcd x.w y.w
        if g>1 then
          if let some r := O.find? (fun q => g%q==0) then
            out := ⟨r,x.p,y.p,min (fee x.j x.p) (fee y.j y.p)⟩::out
  return out.mergeSort (fun a b => decide (b.saving<a.saving ∨ (a.saving=b.saving ∧
    (a.x<b.x ∨ (a.x=b.x ∧ a.y≤b.y)))))

def choose (need : Nat) (ds : List Pair) : Option (List Pair) := Id.run do
  let mut used : List Nat := []
  let mut picked := []
  let mut total := 0
  for d in ds do
    if d.x∉used ∧ d.y∉used then
      picked := d::picked
      used := d.x::d.y::used
      total := total+d.saving
      if total≥need then return some picked
      if picked.length≥3 then return none
  return none

def stronger (O : List Nat) (A B H : Nat) (all good : List Entry) : Option (Nat × List Pair) :=
  good.reverse.findSome? fun x =>
    let ps := all.filter (fun y => x.p≤y.p)
    let used := ps.foldl (fun f y => f+fee y.j y.p) (bigFee O.length H)
    let delta := (2^256*A)-(2^256+1)*B
    if 2^256*A*used < Loss.scale*delta then some (x.p,[]) else
      let needed := (2^256*A*used-Loss.scale*delta)/(2^256*A)+1
      (choose needed (options O ps)).map (fun ds => (x.p,ds))

def explore (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : Nat → Nat → Nat → List Nat → TreeTrace
  | 0,N,t,O => .node ⟨⟨N,t,O⟩,N,0,N,false,[],[]⟩ []
  | k+1,N,t,O =>
    let A : Nat := 3*O.prod
    let B : Nat := 2^t
    let U : Nat := BudgetWalk.cutoff A B O.length
    let L : Nat := max N (B/(A-B)+1)
    let H : Nat := 8*U
    if U≤L then .node ⟨⟨N,t,O⟩,L,0,L,false,[],[]⟩ [] else
      let xs := (collect pool L H O).getD []
      let good := children U (xs.insertionSort BudgetWalk.descending)
        (2^256*A*(H-1)^O.length*(H-3)) ((2^256+1)*B*(H+1)^(O.length+1))
      let picks := good.map Entry.p
      let V : Nat := xs.foldl (fun v x => if x.p<U ∧ x.p∉picks then min v x.p else v) U
      let cost : Nat := xs.foldl (fun f x => if V≤x.p then f+fee x.j x.p else f) (bigFee O.length H)
      let exactFlag : Bool := (V < U) && Nat.ble (Loss.scale*(2^256*A)) (Loss.scale*((2^256+1)*B)+(2^256*A)*cost)
      let selected := stronger O A B H xs good
      let (v,bs) := selected.getD (V,[])
      let children := good.filter (fun y => y.p<v)
      TreeTrace.node ⟨⟨N,t,O⟩,L,H,v,exactFlag,bs,children.map Entry.p⟩ (children.filterMap (fun x =>
        let T := t+((x.p+1)/x.w).log2
        let os := x.p::x.kept
        if cut (x.p+1) T os then none else some (explore pool cut k (x.p+1) T os)))

inductive Draft where
  | nil
  | node (row : Trace) (kids siblings : Draft)

def fill (states : List Trace) : Draft → Routes
  | .nil => .nil
  | .node r kids siblings =>
    let b := states.findIdx (fun t => t.key.N == r.key.N && t.key.t == r.key.t && t.key.O == r.key.O)
    .node r.key.N ⟨b,r.v,r.exactFlag,r.picks⟩ r.bills (fill states kids) (fill states siblings)

structure Bundle where
  row : Trace
  all : List Trace
  count : Nat
  nodes : Draft
  below : Parts

def appendParts : Parts → Parts → Parts
  | .nil,t => t
  | .group k b n c s,t => .group k b n c (appendParts s t)

def emit (pool : ℕ → RowData) (b : Bundle) (rest : Parts) : Parts :=
  let states := b.all.mergeSort (fun a b => a.high ≤ b.high)
  .group b.row.key (Market.make pool (states.map (fun a => ⟨a.key,a.low,a.high,a.v,a.exactFlag,a.picks⟩))) (fill states (.node b.row b.nodes .nil)) b.below rest

def arrange (pool : ℕ → RowData) (cap : Nat) : Nat → TreeTrace → Bundle
  | 0,.node row _ => ⟨row,[row],1,.nil,.nil⟩
  | k+1,.node row kids =>
    kids.foldl (fun acc c =>
      let child := arrange pool cap k c
      if acc.count+child.count ≤ cap then
        ⟨acc.row,child.all++acc.all,acc.count+child.count,.node child.row child.nodes acc.nodes,appendParts child.below acc.below⟩
      else {acc with below := emit pool child acc.below}) ⟨row,[row],1,.nil,.nil⟩

def certificate (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (cap N t : Nat) (O : List Nat) : Parts :=
  emit pool (arrange pool cap 48 (explore pool cut 48 N t O)) .nil

end BudgetWalk.Market.Rebate
namespace BudgetWalk.Literal
open Ambient Market
def cache (cs : List Key) (N t : ℕ) (O : List ℕ) : Bool :=
  cs.any (fun c => c.N == N && c.t == t && c.O == O)
def Closed (cs : List Key) := ∀ k ∈ cs, Dead k.N k.t k.O
theorem nilClosed : Closed [] := by simp [Closed]
theorem pushClosed {k : Key} {ks : List Key} (hk : Dead k.N k.t k.O) (hs : Closed ks) : Closed (k::ks) := by
  intro a h
  rcases List.mem_cons.mp h with rfl | tail
  · exact hk
  · exact hs _ tail
theorem cacheClosed (cs : List Key) (c : Closed cs) (N t : ℕ) (O : List ℕ) :
    cache cs N t O = true → Dead N t O := by
  intro yes
  obtain ⟨k,mem,eq⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
  exact c _ mem
def proposeParts (k : Key) (cs : List Key) := Market.Rebate.certificate pool (cache cs) 240 k.N k.t k.O
theorem stitch (k : Key) (cs : List Key) (p : Market.Rebate.Parts) (c : Closed cs)
    (h : Market.Rebate.Checked pool (cache cs) p := by
      repeat' first | apply Market.Rebate.Checked.group | exact Market.Rebate.Checked.nil
      all_goals decide +kernel)
    (ok : Market.Rebate.hasRoot k.N k.t k.O p = true := by decide +kernel) : Dead k.N k.t k.O :=
  Market.Rebate.close pool valid (cache cs) (cacheClosed cs c) h _ _ _ ok

theorem verifyParts (cs : List Key) (p : Market.Rebate.Parts) (h : Market.Rebate.Checked pool (cache cs) p := by
  repeat' first | apply Market.Rebate.Checked.group | exact Market.Rebate.Checked.nil
  all_goals decide +kernel) : Market.Rebate.Checked pool (cache cs) p := h


def k0_0 : Key := ⟨48,26,[13,19,31,43,71]⟩
def c0_0 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p0_0 : Market.Rebate.Parts := eval% proposeParts k0_0 c0_0
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass0_0 : Market.Rebate.Checked pool (cache c0_0) p0_0 := verifyParts _ _
theorem h0_0 : Dead k0_0.N k0_0.t k0_0.O := stitch _ c0_0 p0_0 nilClosed pass0_0
def k1_0 : Key := ⟨524288,124,[524287,131071,9661,6121,43,13,127,6007,8191,499423]⟩
def c1_0 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_0 : Market.Rebate.Parts := eval% proposeParts k1_0 c1_0
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_0 : Market.Rebate.Checked pool (cache c1_0) p1_0 := verifyParts _ _
theorem h1_0 : Dead k1_0.N k1_0.t k1_0.O := stitch _ c1_0 p1_0 nilClosed pass1_0
def k1_1 : Key := ⟨8192,79,[8191,6007,127,13,43,1951,4831,6121]⟩
def c1_1 : List Key := [k1_0]
set_option maxRecDepth 131072 in
noncomputable def p1_1 : Market.Rebate.Parts := eval% proposeParts k1_1 c1_1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_1 : Market.Rebate.Checked pool (cache c1_1) p1_1 := verifyParts _ _
theorem h1_1 : Dead k1_1.N k1_1.t k1_1.O := stitch _ c1_1 p1_1 (pushClosed h1_0 nilClosed) pass1_1
def k1_2 : Key := ⟨2473454,137,[2473453,524287,16381,13,751,1951,131071,783421,1397761]⟩
def c1_2 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_2 : Market.Rebate.Parts := eval% proposeParts k1_2 c1_2
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_2 : Market.Rebate.Checked pool (cache c1_2) p1_2 := verifyParts _ _
theorem h1_2 : Dead k1_2.N k1_2.t k1_2.O := stitch _ c1_2 p1_2 nilClosed pass1_2
def k1_3 : Key := ⟨1236728,136,[1236727,783421,131071,1951,751,13,127,5503,16381,1048573]⟩
def c1_3 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_3 : Market.Rebate.Parts := eval% proposeParts k1_3 c1_3
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_3 : Market.Rebate.Checked pool (cache c1_3) p1_3 := verifyParts _ _
theorem h1_3 : Dead k1_3.N k1_3.t k1_3.O := stitch _ c1_3 p1_3 nilClosed pass1_3
def k1_4 : Key := ⟨783422,132,[783421,131071,1951,751,13,127,5503,16381,154591,524287]⟩
def c1_4 : List Key := [k1_2,k1_3]
set_option maxRecDepth 131072 in
noncomputable def p1_4 : Market.Rebate.Parts := eval% proposeParts k1_4 c1_4
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_4 : Market.Rebate.Checked pool (cache c1_4) p1_4 := verifyParts _ _
theorem h1_4 : Dead k1_4.N k1_4.t k1_4.O := stitch _ c1_4 p1_4 (pushClosed h1_2 (pushClosed h1_3 nilClosed)) pass1_4
def k1_5 : Key := ⟨524288,133,[524287,154591,16381,5503,127,13,751,12241,131071,249727]⟩
def c1_5 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_5 : Market.Rebate.Parts := eval% proposeParts k1_5 c1_5
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_5 : Market.Rebate.Checked pool (cache c1_5) p1_5 := verifyParts _ _
theorem h1_5 : Dead k1_5.N k1_5.t k1_5.O := stitch _ c1_5 p1_5 nilClosed pass1_5
def k1_6 : Key := ⟨154592,107,[154591,16381,5503,127,13,751,1951,12241,131071]⟩
def c1_6 : List Key := [k1_4,k1_5]
set_option maxRecDepth 131072 in
noncomputable def p1_6 : Market.Rebate.Parts := eval% proposeParts k1_6 c1_6
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_6 : Market.Rebate.Checked pool (cache c1_6) p1_6 := verifyParts _ _
theorem h1_6 : Dead k1_6.N k1_6.t k1_6.O := stitch _ c1_6 p1_6 (pushClosed h1_4 (pushClosed h1_5 nilClosed)) pass1_6
def k1_7 : Key := ⟨154592,92,[154591,12241,751,13,127,5503,8191,15607]⟩
def c1_7 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_7 : Market.Rebate.Parts := eval% proposeParts k1_7 c1_7
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_7 : Market.Rebate.Checked pool (cache c1_7) p1_7 := verifyParts _ _
theorem h1_7 : Dead k1_7.N k1_7.t k1_7.O := stitch _ c1_7 p1_7 nilClosed pass1_7
def k1_8 : Key := ⟨262112,109,[262111,15607,5503,127,13,751,4831,12241,131071]⟩
def c1_8 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_8 : Market.Rebate.Parts := eval% proposeParts k1_8 c1_8
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_8 : Market.Rebate.Checked pool (cache c1_8) p1_8 := verifyParts _ _
theorem h1_8 : Dead k1_8.N k1_8.t k1_8.O := stitch _ c1_8 p1_8 nilClosed pass1_8
def k1_9 : Key := ⟨1048448,135,[1048447,154591,15607,5503,127,13,751,12241,131071,524287]⟩
def c1_9 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_9 : Market.Rebate.Parts := eval% proposeParts k1_9 c1_9
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_9 : Market.Rebate.Checked pool (cache c1_9) p1_9 := verifyParts _ _
theorem h1_9 : Dead k1_9.N k1_9.t k1_9.O := stitch _ c1_9 p1_9 nilClosed pass1_9
def k1_10 : Key := ⟨524288,133,[524287,154591,8191,5503,127,13,751,12241,131071,499423]⟩
def c1_10 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_10 : Market.Rebate.Parts := eval% proposeParts k1_10 c1_10
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_10 : Market.Rebate.Checked pool (cache c1_10) p1_10 := verifyParts _ _
theorem h1_10 : Dead k1_10.N k1_10.t k1_10.O := stitch _ c1_10 p1_10 nilClosed pass1_10
def k1_11 : Key := ⟨154592,109,[154591,15607,8191,5503,127,13,751,12241,131071]⟩
def c1_11 : List Key := [k1_9,k1_10]
set_option maxRecDepth 131072 in
noncomputable def p1_11 : Market.Rebate.Parts := eval% proposeParts k1_11 c1_11
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_11 : Market.Rebate.Checked pool (cache c1_11) p1_11 := verifyParts _ _
theorem h1_11 : Dead k1_11.N k1_11.t k1_11.O := stitch _ c1_11 p1_11 (pushClosed h1_9 (pushClosed h1_10 nilClosed)) pass1_11
def k1_12 : Key := ⟨15608,87,[15607,8191,5503,127,13,751,4831,12241]⟩
def c1_12 : List Key := [k1_7,k1_8,k1_11]
set_option maxRecDepth 131072 in
noncomputable def p1_12 : Market.Rebate.Parts := eval% proposeParts k1_12 c1_12
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_12 : Market.Rebate.Checked pool (cache c1_12) p1_12 := verifyParts _ _
theorem h1_12 : Dead k1_12.N k1_12.t k1_12.O := stitch _ c1_12 p1_12 (pushClosed h1_7 (pushClosed h1_8 (pushClosed h1_11 nilClosed))) pass1_12
def k1_13 : Key := ⟨3302,58,[3301,1951,751,151,43,3061]⟩
def c1_13 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_13 : Market.Rebate.Parts := eval% proposeParts k1_13 c1_13
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_13 : Market.Rebate.Checked pool (cache c1_13) p1_13 := verifyParts _ _
theorem h1_13 : Dead k1_13.N k1_13.t k1_13.O := stitch _ c1_13 p1_13 nilClosed pass1_13
def k1_14 : Key := ⟨3062,57,[3061,127,13,43,151,751,1951]⟩
def c1_14 : List Key := [k1_1,k1_6,k1_12,k1_13]
set_option maxRecDepth 131072 in
noncomputable def p1_14 : Market.Rebate.Parts := eval% proposeParts k1_14 c1_14
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_14 : Market.Rebate.Checked pool (cache c1_14) p1_14 := verifyParts _ _
theorem h1_14 : Dead k1_14.N k1_14.t k1_14.O := stitch _ c1_14 p1_14 (pushClosed h1_1 (pushClosed h1_6 (pushClosed h1_12 (pushClosed h1_13 nilClosed)))) pass1_14
def k1_15 : Key := ⟨391712,103,[391711,16381,9661,127,43,61,751,1663,131071]⟩
def c1_15 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_15 : Market.Rebate.Parts := eval% proposeParts k1_15 c1_15
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_15 : Market.Rebate.Checked pool (cache c1_15) p1_15 := verifyParts _ _
theorem h1_15 : Dead k1_15.N k1_15.t k1_15.O := stitch _ c1_15 p1_15 nilClosed pass1_15
def k1_16 : Key := ⟨131072,98,[131071,12241,1663,751,61,43,127,9661,16381]⟩
def c1_16 : List Key := [k1_15]
set_option maxRecDepth 131072 in
noncomputable def p1_16 : Market.Rebate.Parts := eval% proposeParts k1_16 c1_16
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_16 : Market.Rebate.Checked pool (cache c1_16) p1_16 := verifyParts _ _
theorem h1_16 : Dead k1_16.N k1_16.t k1_16.O := stitch _ c1_16 p1_16 (pushClosed h1_15 nilClosed) pass1_16
def k1_17 : Key := ⟨131072,99,[131071,8191,6007,127,43,61,1663,4831,12241]⟩
def c1_17 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_17 : Market.Rebate.Parts := eval% proposeParts k1_17 c1_17
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_17 : Market.Rebate.Checked pool (cache c1_17) p1_17 := verifyParts _ _
theorem h1_17 : Dead k1_17.N k1_17.t k1_17.O := stitch _ c1_17 p1_17 nilClosed pass1_17
def k1_18 : Key := ⟨12242,82,[12241,4831,1663,61,43,127,6007,8191]⟩
def c1_18 : List Key := [k1_17]
set_option maxRecDepth 131072 in
noncomputable def p1_18 : Market.Rebate.Parts := eval% proposeParts k1_18 c1_18
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_18 : Market.Rebate.Checked pool (cache c1_18) p1_18 := verifyParts _ _
theorem h1_18 : Dead k1_18.N k1_18.t k1_18.O := stitch _ c1_18 p1_18 (pushClosed h1_17 nilClosed) pass1_18
def k1_19 : Key := ⟨154592,108,[154591,16381,6121,1663,751,61,127,5503,131071]⟩
def c1_19 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_19 : Market.Rebate.Parts := eval% proposeParts k1_19 c1_19
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_19 : Market.Rebate.Checked pool (cache c1_19) p1_19 := verifyParts _ _
theorem h1_19 : Dead k1_19.N k1_19.t k1_19.O := stitch _ c1_19 p1_19 nilClosed pass1_19
def k1_20 : Key := ⟨6122,72,[6121,4831,1663,751,61,127,5503]⟩
def c1_20 : List Key := [k1_19]
set_option maxRecDepth 131072 in
noncomputable def p1_20 : Market.Rebate.Parts := eval% proposeParts k1_20 c1_20
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_20 : Market.Rebate.Checked pool (cache c1_20) p1_20 := verifyParts _ _
theorem h1_20 : Dead k1_20.N k1_20.t k1_20.O := stitch _ c1_20 p1_20 (pushClosed h1_19 nilClosed) pass1_20
def k1_21 : Key := ⟨3062,59,[3061,127,43,61,151,751,1663]⟩
def c1_21 : List Key := [k1_16,k1_18,k1_20]
set_option maxRecDepth 131072 in
noncomputable def p1_21 : Market.Rebate.Parts := eval% proposeParts k1_21 c1_21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_21 : Market.Rebate.Checked pool (cache c1_21) p1_21 := verifyParts _ _
theorem h1_21 : Dead k1_21.N k1_21.t k1_21.O := stitch _ c1_21 p1_21 (pushClosed h1_16 (pushClosed h1_18 (pushClosed h1_20 nilClosed))) pass1_21
def k1_22 : Key := ⟨8192,84,[8191,4831,1663,43,127,1531,1951,6007]⟩
def c1_22 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_22 : Market.Rebate.Parts := eval% proposeParts k1_22 c1_22
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_22 : Market.Rebate.Checked pool (cache c1_22) p1_22 := verifyParts _ _
theorem h1_22 : Dead k1_22.N k1_22.t k1_22.O := stitch _ c1_22 p1_22 nilClosed pass1_22
def k1_23 : Key := ⟨1952,63,[1951,1531,127,43,151,751,1663]⟩
def c1_23 : List Key := [k1_22]
set_option maxRecDepth 131072 in
noncomputable def p1_23 : Market.Rebate.Parts := eval% proposeParts k1_23 c1_23
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_23 : Market.Rebate.Checked pool (cache c1_23) p1_23 := verifyParts _ _
theorem h1_23 : Dead k1_23.N k1_23.t k1_23.O := stitch _ c1_23 p1_23 (pushClosed h1_22 nilClosed) pass1_23
def k1_24 : Key := ⟨752,49,[751,151,61,43,13,127,383]⟩
def c1_24 : List Key := [k1_14,k1_21,k1_23]
set_option maxRecDepth 131072 in
noncomputable def p1_24 : Market.Rebate.Parts := eval% proposeParts k1_24 c1_24
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_24 : Market.Rebate.Checked pool (cache c1_24) p1_24 := verifyParts _ _
theorem h1_24 : Dead k1_24.N k1_24.t k1_24.O := stitch _ c1_24 p1_24 (pushClosed h1_14 (pushClosed h1_21 (pushClosed h1_23 nilClosed))) pass1_24
def k1_25 : Key := ⟨16382,74,[16381,5503,127,13,47,151,487,12241]⟩
def c1_25 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_25 : Market.Rebate.Parts := eval% proposeParts k1_25 c1_25
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_25 : Market.Rebate.Checked pool (cache c1_25) p1_25 := verifyParts _ _
theorem h1_25 : Dead k1_25.N k1_25.t k1_25.O := stitch _ c1_25 p1_25 nilClosed pass1_25
def k1_26 : Key := ⟨524288,119,[524287,131071,151,47,13,127,5503,8191,15583,391711]⟩
def c1_26 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_26 : Market.Rebate.Parts := eval% proposeParts k1_26 c1_26
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_26 : Market.Rebate.Checked pool (cache c1_26) p1_26 := verifyParts _ _
theorem h1_26 : Dead k1_26.N k1_26.t k1_26.O := stitch _ c1_26 p1_26 nilClosed pass1_26
def k1_27 : Key := ⟨391712,105,[391711,131071,151,47,13,127,5503,15583,262111]⟩
def c1_27 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_27 : Market.Rebate.Parts := eval% proposeParts k1_27 c1_27
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_27 : Market.Rebate.Checked pool (cache c1_27) p1_27 := verifyParts _ _
theorem h1_27 : Dead k1_27.N k1_27.t k1_27.O := stitch _ c1_27 p1_27 nilClosed pass1_27
def k1_28 : Key := ⟨131072,95,[131071,12241,151,47,13,127,5503,8191,15583]⟩
def c1_28 : List Key := [k1_26,k1_27]
set_option maxRecDepth 131072 in
noncomputable def p1_28 : Market.Rebate.Parts := eval% proposeParts k1_28 c1_28
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_28 : Market.Rebate.Checked pool (cache c1_28) p1_28 := verifyParts _ _
theorem h1_28 : Dead k1_28.N k1_28.t k1_28.O := stitch _ c1_28 p1_28 (pushClosed h1_26 (pushClosed h1_27 nilClosed)) pass1_28
def k1_29 : Key := ⟨12242,73,[12241,487,151,47,13,127,5503,8191]⟩
def c1_29 : List Key := [k1_25,k1_28]
set_option maxRecDepth 131072 in
noncomputable def p1_29 : Market.Rebate.Parts := eval% proposeParts k1_29 c1_29
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_29 : Market.Rebate.Checked pool (cache c1_29) p1_29 := verifyParts _ _
theorem h1_29 : Dead k1_29.N k1_29.t k1_29.O := stitch _ c1_29 p1_29 (pushClosed h1_25 (pushClosed h1_28 nilClosed)) pass1_29
def k1_30 : Key := ⟨24482,72,[24481,8191,4831,127,13,43,47,487]⟩
def c1_30 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_30 : Market.Rebate.Parts := eval% proposeParts k1_30 c1_30
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_30 : Market.Rebate.Checked pool (cache c1_30) p1_30 := verifyParts _ _
theorem h1_30 : Dead k1_30.N k1_30.t k1_30.O := stitch _ c1_30 p1_30 nilClosed pass1_30
def k1_31 : Key := ⟨8192,70,[8191,4831,127,13,43,47,487,6121]⟩
def c1_31 : List Key := [k1_30]
set_option maxRecDepth 131072 in
noncomputable def p1_31 : Market.Rebate.Parts := eval% proposeParts k1_31 c1_31
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_31 : Market.Rebate.Checked pool (cache c1_31) p1_31 := verifyParts _ _
theorem h1_31 : Dead k1_31.N k1_31.t k1_31.O := stitch _ c1_31 p1_31 (pushClosed h1_30 nilClosed) pass1_31
def k1_32 : Key := ⟨4832,56,[4831,127,13,43,47,487,3061]⟩
def c1_32 : List Key := [k1_31]
set_option maxRecDepth 131072 in
noncomputable def p1_32 : Market.Rebate.Parts := eval% proposeParts k1_32 c1_32
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_32 : Market.Rebate.Checked pool (cache c1_32) p1_32 := verifyParts _ _
theorem h1_32 : Dead k1_32.N k1_32.t k1_32.O := stitch _ c1_32 p1_32 (pushClosed h1_31 nilClosed) pass1_32
def k1_33 : Key := ⟨1532,50,[1531,127,13,43,47,151,487]⟩
def c1_33 : List Key := [k1_29,k1_32]
set_option maxRecDepth 131072 in
noncomputable def p1_33 : Market.Rebate.Parts := eval% proposeParts k1_33 c1_33
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_33 : Market.Rebate.Checked pool (cache c1_33) p1_33 := verifyParts _ _
theorem h1_33 : Dead k1_33.N k1_33.t k1_33.O := stitch _ c1_33 p1_33 (pushClosed h1_29 (pushClosed h1_32 nilClosed)) pass1_33
def k1_34 : Key := ⟨26408,70,[26407,8191,751,61,4831,8221]⟩
def c1_34 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_34 : Market.Rebate.Parts := eval% proposeParts k1_34 c1_34
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_34 : Market.Rebate.Checked pool (cache c1_34) p1_34 := verifyParts _ _
theorem h1_34 : Dead k1_34.N k1_34.t k1_34.O := stitch _ c1_34 p1_34 nilClosed pass1_34
def k1_35 : Key := ⟨752,43,[751,151,61,13,127,257]⟩
def c1_35 : List Key := [k1_34]
set_option maxRecDepth 131072 in
noncomputable def p1_35 : Market.Rebate.Parts := eval% proposeParts k1_35 c1_35
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_35 : Market.Rebate.Checked pool (cache c1_35) p1_35 := verifyParts _ _
theorem h1_35 : Dead k1_35.N k1_35.t k1_35.O := stitch _ c1_35 p1_35 (pushClosed h1_34 nilClosed) pass1_35
def k1_36 : Key := ⟨262112,101,[262111,131071,5503,1951,47,13,127,191,154591]⟩
def c1_36 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_36 : Market.Rebate.Parts := eval% proposeParts k1_36 c1_36
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_36 : Market.Rebate.Checked pool (cache c1_36) p1_36 := verifyParts _ _
theorem h1_36 : Dead k1_36.N k1_36.t k1_36.O := stitch _ c1_36 p1_36 nilClosed pass1_36
def k1_37 : Key := ⟨524288,122,[524287,154591,8191,191,127,13,47,5503,131071,249727]⟩
def c1_37 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_37 : Market.Rebate.Parts := eval% proposeParts k1_37 c1_37
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_37 : Market.Rebate.Checked pool (cache c1_37) p1_37 := verifyParts _ _
theorem h1_37 : Dead k1_37.N k1_37.t k1_37.O := stitch _ c1_37 p1_37 nilClosed pass1_37
def k1_38 : Key := ⟨154592,96,[154591,8191,191,127,13,47,1951,5503,131071]⟩
def c1_38 : List Key := [k1_36,k1_37]
set_option maxRecDepth 131072 in
noncomputable def p1_38 : Market.Rebate.Parts := eval% proposeParts k1_38 c1_38
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_38 : Market.Rebate.Checked pool (cache c1_38) p1_38 := verifyParts _ _
theorem h1_38 : Dead k1_38.N k1_38.t k1_38.O := stitch _ c1_38 p1_38 (pushClosed h1_36 (pushClosed h1_37 nilClosed)) pass1_38
def k1_39 : Key := ⟨1952,49,[1951,151,47,43,13,127,191]⟩
def c1_39 : List Key := [k1_38]
set_option maxRecDepth 131072 in
noncomputable def p1_39 : Market.Rebate.Parts := eval% proposeParts k1_39 c1_39
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_39 : Market.Rebate.Checked pool (cache c1_39) p1_39 := verifyParts _ _
theorem h1_39 : Dead k1_39.N k1_39.t k1_39.O := stitch _ c1_39 p1_39 (pushClosed h1_38 nilClosed) pass1_39
def k1_40 : Key := ⟨131072,87,[131071,8191,1663,61,47,43,127,191,9661]⟩
def c1_40 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_40 : Market.Rebate.Parts := eval% proposeParts k1_40 c1_40
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_40 : Market.Rebate.Checked pool (cache c1_40) p1_40 := verifyParts _ _
theorem h1_40 : Dead k1_40.N k1_40.t k1_40.O := stitch _ c1_40 p1_40 nilClosed pass1_40
def k1_41 : Key := ⟨152,38,[151,61,47,43,13,3,127]⟩
def c1_41 : List Key := [k1_24,k1_33,k1_35,k1_39,k1_40]
set_option maxRecDepth 131072 in
noncomputable def p1_41 : Market.Rebate.Parts := eval% proposeParts k1_41 c1_41
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_41 : Market.Rebate.Checked pool (cache c1_41) p1_41 := verifyParts _ _
theorem h1_41 : Dead k1_41.N k1_41.t k1_41.O := stitch _ c1_41 p1_41 (pushClosed h1_24 (pushClosed h1_33 (pushClosed h1_35 (pushClosed h1_39 (pushClosed h1_40 nilClosed))))) pass1_41
def k1_42 : Key := ⟨488,37,[487,103,3,43,47,151]⟩
def c1_42 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_42 : Market.Rebate.Parts := eval% proposeParts k1_42 c1_42
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_42 : Market.Rebate.Checked pool (cache c1_42) p1_42 := verifyParts _ _
theorem h1_42 : Dead k1_42.N k1_42.t k1_42.O := stitch _ c1_42 p1_42 nilClosed pass1_42
def k1_43 : Key := ⟨4832,49,[4831,61,47,43,103,3061]⟩
def c1_43 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_43 : Market.Rebate.Parts := eval% proposeParts k1_43 c1_43
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_43 : Market.Rebate.Checked pool (cache c1_43) p1_43 := verifyParts _ _
theorem h1_43 : Dead k1_43.N k1_43.t k1_43.O := stitch _ c1_43 p1_43 nilClosed pass1_43
def k1_44 : Key := ⟨3062,49,[3061,151,47,43,103,1951]⟩
def c1_44 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_44 : Market.Rebate.Parts := eval% proposeParts k1_44 c1_44
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_44 : Market.Rebate.Checked pool (cache c1_44) p1_44 := verifyParts _ _
theorem h1_44 : Dead k1_44.N k1_44.t k1_44.O := stitch _ c1_44 p1_44 nilClosed pass1_44
def k1_45 : Key := ⟨154592,88,[154591,8191,383,103,43,61,6007,131071]⟩
def c1_45 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_45 : Market.Rebate.Parts := eval% proposeParts k1_45 c1_45
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_45 : Market.Rebate.Checked pool (cache c1_45) p1_45 := verifyParts _ _
theorem h1_45 : Dead k1_45.N k1_45.t k1_45.O := stitch _ c1_45 p1_45 nilClosed pass1_45
def k1_46 : Key := ⟨6008,53,[6007,61,43,103,383,4831]⟩
def c1_46 : List Key := [k1_45]
set_option maxRecDepth 131072 in
noncomputable def p1_46 : Market.Rebate.Parts := eval% proposeParts k1_46 c1_46
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_46 : Market.Rebate.Checked pool (cache c1_46) p1_46 := verifyParts _ _
theorem h1_46 : Dead k1_46.N k1_46.t k1_46.O := stitch _ c1_46 p1_46 (pushClosed h1_45 nilClosed) pass1_46
def k1_47 : Key := ⟨384,41,[383,103,43,47,61,151]⟩
def c1_47 : List Key := [k1_43,k1_44,k1_46]
set_option maxRecDepth 131072 in
noncomputable def p1_47 : Market.Rebate.Parts := eval% proposeParts k1_47 c1_47
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_47 : Market.Rebate.Checked pool (cache c1_47) p1_47 := verifyParts _ _
theorem h1_47 : Dead k1_47.N k1_47.t k1_47.O := stitch _ c1_47 p1_47 (pushClosed h1_43 (pushClosed h1_44 (pushClosed h1_46 nilClosed))) pass1_47
def k1_48 : Key := ⟨152,34,[151,61,47,43,3,103]⟩
def c1_48 : List Key := [k1_42,k1_47]
set_option maxRecDepth 131072 in
noncomputable def p1_48 : Market.Rebate.Parts := eval% proposeParts k1_48 c1_48
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_48 : Market.Rebate.Checked pool (cache c1_48) p1_48 := verifyParts _ _
theorem h1_48 : Dead k1_48.N k1_48.t k1_48.O := stitch _ c1_48 p1_48 (pushClosed h1_42 (pushClosed h1_47 nilClosed)) pass1_48
def k1_49 : Key := ⟨524288,109,[524287,58367,1951,751,43,127,823,8191,131071]⟩
def c1_49 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_49 : Market.Rebate.Parts := eval% proposeParts k1_49 c1_49
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_49 : Market.Rebate.Checked pool (cache c1_49) p1_49 := verifyParts _ _
theorem h1_49 : Dead k1_49.N k1_49.t k1_49.O := stitch _ c1_49 p1_49 nilClosed pass1_49
def k1_50 : Key := ⟨8192,63,[8191,823,127,43,19,3,751,1951]⟩
def c1_50 : List Key := [k1_49]
set_option maxRecDepth 131072 in
noncomputable def p1_50 : Market.Rebate.Parts := eval% proposeParts k1_50 c1_50
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_50 : Market.Rebate.Checked pool (cache c1_50) p1_50 := verifyParts _ _
theorem h1_50 : Dead k1_50.N k1_50.t k1_50.O := stitch _ c1_50 p1_50 (pushClosed h1_49 nilClosed) pass1_50
def k1_51 : Key := ⟨752,42,[751,103,3,19,43,61,127]⟩
def c1_51 : List Key := [k1_50]
set_option maxRecDepth 131072 in
noncomputable def p1_51 : Market.Rebate.Parts := eval% proposeParts k1_51 c1_51
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_51 : Market.Rebate.Checked pool (cache c1_51) p1_51 := verifyParts _ _
theorem h1_51 : Dead k1_51.N k1_51.t k1_51.O := stitch _ c1_51 p1_51 (pushClosed h1_50 nilClosed) pass1_51
def k1_52 : Key := ⟨8192,62,[8191,1213,127,47,43,3,103,1951]⟩
def c1_52 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_52 : Market.Rebate.Parts := eval% proposeParts k1_52 c1_52
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_52 : Market.Rebate.Checked pool (cache c1_52) p1_52 := verifyParts _ _
theorem h1_52 : Dead k1_52.N k1_52.t k1_52.O := stitch _ c1_52 p1_52 nilClosed pass1_52
def k1_53 : Key := ⟨1048448,118,[1048447,131071,823,127,61,47,43,6143,19423,524287]⟩
def c1_53 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_53 : Market.Rebate.Parts := eval% proposeParts k1_53 c1_53
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_53 : Market.Rebate.Checked pool (cache c1_53) p1_53 := verifyParts _ _
theorem h1_53 : Dead k1_53.N k1_53.t k1_53.O := stitch _ c1_53 p1_53 nilClosed pass1_53
def k1_54 : Key := ⟨524288,111,[524287,19423,6143,43,47,61,127,823,8191,131071]⟩
def c1_54 : List Key := [k1_53]
set_option maxRecDepth 131072 in
noncomputable def p1_54 : Market.Rebate.Parts := eval% proposeParts k1_54 c1_54
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_54 : Market.Rebate.Checked pool (cache c1_54) p1_54 := verifyParts _ _
theorem h1_54 : Dead k1_54.N k1_54.t k1_54.O := stitch _ c1_54 p1_54 (pushClosed h1_53 nilClosed) pass1_54
def k1_55 : Key := ⟨131072,92,[131071,8191,823,127,61,47,43,6143,19423]⟩
def c1_55 : List Key := [k1_54]
set_option maxRecDepth 131072 in
noncomputable def p1_55 : Market.Rebate.Parts := eval% proposeParts k1_55 c1_55
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_55 : Market.Rebate.Checked pool (cache c1_55) p1_55 := verifyParts _ _
theorem h1_55 : Dead k1_55.N k1_55.t k1_55.O := stitch _ c1_55 p1_55 (pushClosed h1_54 nilClosed) pass1_55
def k1_56 : Key := ⟨8192,70,[8191,823,127,61,47,43,607,6143]⟩
def c1_56 : List Key := [k1_55]
set_option maxRecDepth 131072 in
noncomputable def p1_56 : Market.Rebate.Parts := eval% proposeParts k1_56 c1_56
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_56 : Market.Rebate.Checked pool (cache c1_56) p1_56 := verifyParts _ _
theorem h1_56 : Dead k1_56.N k1_56.t k1_56.O := stitch _ c1_56 p1_56 (pushClosed h1_55 nilClosed) pass1_56
def k1_57 : Key := ⟨524288,111,[524287,31231,5503,607,3,47,127,823,8191,131071]⟩
def c1_57 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_57 : Market.Rebate.Parts := eval% proposeParts k1_57 c1_57
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_57 : Market.Rebate.Checked pool (cache c1_57) p1_57 := verifyParts _ _
theorem h1_57 : Dead k1_57.N k1_57.t k1_57.O := stitch _ c1_57 p1_57 nilClosed pass1_57
def k1_58 : Key := ⟨5504,53,[5503,607,3,47,61,127,823]⟩
def c1_58 : List Key := [k1_57]
set_option maxRecDepth 131072 in
noncomputable def p1_58 : Market.Rebate.Parts := eval% proposeParts k1_58 c1_58
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_58 : Market.Rebate.Checked pool (cache c1_58) p1_58 := verifyParts _ _
theorem h1_58 : Dead k1_58.N k1_58.t k1_58.O := stitch _ c1_58 p1_58 (pushClosed h1_57 nilClosed) pass1_58
def k1_59 : Key := ⟨31232,74,[31231,8191,103,3,43,127,751,19423]⟩
def c1_59 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_59 : Market.Rebate.Parts := eval% proposeParts k1_59 c1_59
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_59 : Market.Rebate.Checked pool (cache c1_59) p1_59 := verifyParts _ _
theorem h1_59 : Dead k1_59.N k1_59.t k1_59.O := stitch _ c1_59 p1_59 nilClosed pass1_59
def k1_60 : Key := ⟨131072,83,[131071,19423,751,61,43,3,8191,26161]⟩
def c1_60 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_60 : Market.Rebate.Parts := eval% proposeParts k1_60 c1_60
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_60 : Market.Rebate.Checked pool (cache c1_60) p1_60 := verifyParts _ _
theorem h1_60 : Dead k1_60.N k1_60.t k1_60.O := stitch _ c1_60 p1_60 nilClosed pass1_60
def k1_61 : Key := ⟨19424,65,[19423,751,127,61,43,3,103,8191]⟩
def c1_61 : List Key := [k1_59,k1_60]
set_option maxRecDepth 131072 in
noncomputable def p1_61 : Market.Rebate.Parts := eval% proposeParts k1_61 c1_61
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_61 : Market.Rebate.Checked pool (cache c1_61) p1_61 := verifyParts _ _
theorem h1_61 : Dead k1_61.N k1_61.t k1_61.O := stitch _ c1_61 p1_61 (pushClosed h1_59 (pushClosed h1_60 nilClosed)) pass1_61
def k1_62 : Key := ⟨6152192,116,[6152191,524287,26161,607,3,43,61,16381,4194271]⟩
def c1_62 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_62 : Market.Rebate.Parts := eval% proposeParts k1_62 c1_62
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_62 : Market.Rebate.Checked pool (cache c1_62) p1_62 := verifyParts _ _
theorem h1_62 : Dead k1_62.N k1_62.t k1_62.O := stitch _ c1_62 p1_62 nilClosed pass1_62
def k1_63 : Key := ⟨131072,79,[131071,16381,751,61,43,3,607,26161]⟩
def c1_63 : List Key := [k1_62]
set_option maxRecDepth 131072 in
noncomputable def p1_63 : Market.Rebate.Parts := eval% proposeParts k1_63 c1_63
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_63 : Market.Rebate.Checked pool (cache c1_63) p1_63 := verifyParts _ _
theorem h1_63 : Dead k1_63.N k1_63.t k1_63.O := stitch _ c1_63 p1_63 (pushClosed h1_62 nilClosed) pass1_63
def k1_64 : Key := ⟨16382,61,[16381,751,127,61,43,3,103,607]⟩
def c1_64 : List Key := [k1_63]
set_option maxRecDepth 131072 in
noncomputable def p1_64 : Market.Rebate.Parts := eval% proposeParts k1_64 c1_64
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_64 : Market.Rebate.Checked pool (cache c1_64) p1_64 := verifyParts _ _
theorem h1_64 : Dead k1_64.N k1_64.t k1_64.O := stitch _ c1_64 p1_64 (pushClosed h1_63 nilClosed) pass1_64
def k1_65 : Key := ⟨131072,85,[131071,13183,751,127,61,3,8191,52201]⟩
def c1_65 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_65 : Market.Rebate.Parts := eval% proposeParts k1_65 c1_65
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_65 : Market.Rebate.Checked pool (cache c1_65) p1_65 := verifyParts _ _
theorem h1_65 : Dead k1_65.N k1_65.t k1_65.O := stitch _ c1_65 p1_65 nilClosed pass1_65
def k1_66 : Key := ⟨13184,67,[13183,751,127,61,43,3,607,8191]⟩
def c1_66 : List Key := [k1_65]
set_option maxRecDepth 131072 in
noncomputable def p1_66 : Market.Rebate.Parts := eval% proposeParts k1_66 c1_66
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_66 : Market.Rebate.Checked pool (cache c1_66) p1_66 := verifyParts _ _
theorem h1_66 : Dead k1_66.N k1_66.t k1_66.O := stitch _ c1_66 p1_66 (pushClosed h1_65 nilClosed) pass1_66
def k1_67 : Key := ⟨8192,60,[8191,607,103,3,43,61,127,751]⟩
def c1_67 : List Key := [k1_61,k1_64,k1_66]
set_option maxRecDepth 131072 in
noncomputable def p1_67 : Market.Rebate.Parts := eval% proposeParts k1_67 c1_67
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_67 : Market.Rebate.Checked pool (cache c1_67) p1_67 := verifyParts _ _
theorem h1_67 : Dead k1_67.N k1_67.t k1_67.O := stitch _ c1_67 p1_67 (pushClosed h1_61 (pushClosed h1_64 (pushClosed h1_66 nilClosed))) pass1_67
def k1_68 : Key := ⟨155384,83,[155383,751,127,61,43,103,6143,131071]⟩
def c1_68 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_68 : Market.Rebate.Parts := eval% proposeParts k1_68 c1_68
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_68 : Market.Rebate.Checked pool (cache c1_68) p1_68 := verifyParts _ _
theorem h1_68 : Dead k1_68.N k1_68.t k1_68.O := stitch _ c1_68 p1_68 nilClosed pass1_68
def k1_69 : Key := ⟨6144,58,[6143,607,103,43,61,127,751]⟩
def c1_69 : List Key := [k1_68]
set_option maxRecDepth 131072 in
noncomputable def p1_69 : Market.Rebate.Parts := eval% proposeParts k1_69 c1_69
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_69 : Market.Rebate.Checked pool (cache c1_69) p1_69 := verifyParts _ _
theorem h1_69 : Dead k1_69.N k1_69.t k1_69.O := stitch _ c1_69 p1_69 (pushClosed h1_68 nilClosed) pass1_69
def k1_70 : Key := ⟨131072,72,[131071,6007,103,3,43,61,127,19423]⟩
def c1_70 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_70 : Market.Rebate.Parts := eval% proposeParts k1_70 c1_70
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_70 : Market.Rebate.Checked pool (cache c1_70) p1_70 := verifyParts _ _
theorem h1_70 : Dead k1_70.N k1_70.t k1_70.O := stitch _ c1_70 p1_70 nilClosed pass1_70
def k1_71 : Key := ⟨6008,50,[6007,607,103,3,43,61,127]⟩
def c1_71 : List Key := [k1_70]
set_option maxRecDepth 131072 in
noncomputable def p1_71 : Market.Rebate.Parts := eval% proposeParts k1_71 c1_71
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_71 : Market.Rebate.Checked pool (cache c1_71) p1_71 := verifyParts _ _
theorem h1_71 : Dead k1_71.N k1_71.t k1_71.O := stitch _ c1_71 p1_71 (pushClosed h1_70 nilClosed) pass1_71
def k1_72 : Key := ⟨608,43,[607,103,3,43,47,61,127]⟩
def c1_72 : List Key := [k1_52,k1_56,k1_58,k1_67,k1_69,k1_71]
set_option maxRecDepth 131072 in
noncomputable def p1_72 : Market.Rebate.Parts := eval% proposeParts k1_72 c1_72
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_72 : Market.Rebate.Checked pool (cache c1_72) p1_72 := verifyParts _ _
theorem h1_72 : Dead k1_72.N k1_72.t k1_72.O := stitch _ c1_72 p1_72 (pushClosed h1_52 (pushClosed h1_56 (pushClosed h1_58 (pushClosed h1_67 (pushClosed h1_69 (pushClosed h1_71 nilClosed)))))) pass1_72
def k1_73 : Key := ⟨262112,89,[262111,3571,127,61,103,383,5503,131071]⟩
def c1_73 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_73 : Market.Rebate.Parts := eval% proposeParts k1_73 c1_73
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_73 : Market.Rebate.Checked pool (cache c1_73) p1_73 := verifyParts _ _
theorem h1_73 : Dead k1_73.N k1_73.t k1_73.O := stitch _ c1_73 p1_73 nilClosed pass1_73
def k1_74 : Key := ⟨8192,67,[8191,3571,127,61,103,383,5503]⟩
def c1_74 : List Key := [k1_73]
set_option maxRecDepth 131072 in
noncomputable def p1_74 : Market.Rebate.Parts := eval% proposeParts k1_74 c1_74
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_74 : Market.Rebate.Checked pool (cache c1_74) p1_74 := verifyParts _ _
theorem h1_74 : Dead k1_74.N k1_74.t k1_74.O := stitch _ c1_74 p1_74 (pushClosed h1_73 nilClosed) pass1_74
def k1_75 : Key := ⟨1952,50,[1951,127,47,43,19,103,383]⟩
def c1_75 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def p1_75 : Market.Rebate.Parts := eval% proposeParts k1_75 c1_75
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_75 : Market.Rebate.Checked pool (cache c1_75) p1_75 := verifyParts _ _
theorem h1_75 : Dead k1_75.N k1_75.t k1_75.O := stitch _ c1_75 p1_75 nilClosed pass1_75
def k1_76 : Key := ⟨128,38,[127,61,47,43,19,3,103]⟩
def c1_76 : List Key := [k1_51,k1_72,k1_74,k1_75]
set_option maxRecDepth 131072 in
noncomputable def p1_76 : Market.Rebate.Parts := eval% proposeParts k1_76 c1_76
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_76 : Market.Rebate.Checked pool (cache c1_76) p1_76 := verifyParts _ _
theorem h1_76 : Dead k1_76.N k1_76.t k1_76.O := stitch _ c1_76 p1_76 (pushClosed h1_51 (pushClosed h1_72 (pushClosed h1_74 (pushClosed h1_75 nilClosed)))) pass1_76
def k1_77 : Key := ⟨62,28,[61,47,43,19,13,3]⟩
def c1_77 : List Key := [k1_41,k1_48,k1_76]
set_option maxRecDepth 131072 in
noncomputable def p1_77 : Market.Rebate.Parts := eval% proposeParts k1_77 c1_77
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_77 : Market.Rebate.Checked pool (cache c1_77) p1_77 := verifyParts _ _
theorem h1_77 : Dead k1_77.N k1_77.t k1_77.O := stitch _ c1_77 p1_77 (pushClosed h1_41 (pushClosed h1_48 (pushClosed h1_76 nilClosed))) pass1_77
def k1_78 : Key := ⟨48,27,[3,13,19,31,43,47]⟩
def c1_78 : List Key := [k1_77]
set_option maxRecDepth 131072 in
noncomputable def p1_78 : Market.Rebate.Parts := eval% proposeParts k1_78 c1_78
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem pass1_78 : Market.Rebate.Checked pool (cache c1_78) p1_78 := verifyParts _ _
theorem h1_78 : Dead k1_78.N k1_78.t k1_78.O := stitch _ c1_78 p1_78 (pushClosed h1_77 nilClosed) pass1_78
theorem root0 : Dead 48 26 [13, 19, 31, 43, 71] := h0_0
theorem root1 : Dead 48 27 [3, 13, 19, 31, 43, 47] := h1_78
end BudgetWalk.Literal
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1.H4 := by
  intro P pr sub ld hi lo n17 n37
  have alternative := Gap.C.force P pr sub
    (by simpa [Gap.shifts,Gap.supportProd,Nat.add_comm] using ld)
    (by simpa [Gap.shifts,Gap.supportProd,Nat.add_comm] using lo) n17 n37
  by_cases h47 : 47∈P
  · have e : BudgetWalk.WideStart.core = insert 47 Gap.fortyThreeCore := by decide
    have c : BudgetWalk.WideStart.core ⊆ P := by rw [e]; exact Finset.insert_subset_iff.mpr ⟨h47,sub⟩
    exact BudgetWalk.Literal.root1 _ (BudgetWalk.WideStart.normalize pr c n17 n37 ld hi lo)
  · have h71 := alternative.resolve_left h47
    have e : BudgetWalk.NarrowStart.core = insert 71 Gap.fortyThreeCore := by decide
    have c : BudgetWalk.NarrowStart.core ⊆ P := by rw [e]; exact Finset.insert_subset_iff.mpr ⟨h71,sub⟩
    exact BudgetWalk.Literal.root0 _ (BudgetWalk.NarrowStart.normalize pr c n17 n37 h47 ld hi lo)



