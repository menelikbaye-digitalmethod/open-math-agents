import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1

/-!
# Residual supports when 43 is present and 17 and 37 are absent

Separate the ten forced primes, cap the least new prime through the unused
odd factors and account for the first new prime's successor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H4_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti mersenne_bound two_mul_le)

def H1 : Prop := ∀ p : ℕ, ∀ T : Finset ℕ,
    p∈({47,71,113,191}:Finset ℕ) →
    (∀ r∈T, r.Prime ∧ p<r ∧
      r∉({5,7,11,13,17,19,23,31,37,43,137,547}:Finset ℕ)) →
    (∃ a : ℕ, (∏ r∈T, (r+1))∣2^a*(if p=47 then 46424391 else if p=71 then 23376821 else if p=113 then 5874531 else 188660823)*(∏ r∈T,r)) →
    8388608*(p+1)*(∏ r∈T, (r+1))<8889777*p*(∏ r∈T,r) →
    2^256*8889777*p*(∏ r∈T,r)≤(2^256+1)*8388608*(p+1)*(∏ r∈T, (r+1)) →
    False

def H2 : Prop := ∀ p : ℕ, ∀ T : Finset ℕ,
    p∈({61,103,127,151}:Finset ℕ) →
    (∀ r∈T, r.Prime ∧ p<r ∧
      r∉({5,7,11,13,17,19,23,31,37,43,137,547}:Finset ℕ)) →
    (∃ a : ℕ, (∏ r∈T, (r+1))∣2^a*(if p=61 then 5830929 else if p=103 then 23478129 else if p=127 then 376333893 else 23550111)*(∏ r∈T,r)) →
    8388608*(p+1)*(∏ r∈T, (r+1))<8889777*p*(∏ r∈T,r) →
    2^256*8889777*p*(∏ r∈T,r)≤(2^256+1)*8388608*(p+1)*(∏ r∈T, (r+1)) →
    False

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1.H4 := by
  intro h1 h2 P prime contains hLedger strict close no17 no37
  classical
  let shifts (D : Finset ℕ) : ℕ := ∏ q ∈ D, (1 + q)

  let supportProd (D : Finset ℕ) : ℕ := ∏ q ∈ D, q

  have odd_factor_of_shift {q : ℕ} (hnot : ¬∃ k : ℕ, 1+q = 2^k) :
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

  have child_size {q p : ℕ} (pr : q.Prime) (hodd : q ≠ 2) (pp : p.Prime)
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

  let primeWeightProduct (w : ℕ → ℚ) (n : ℕ) : ℚ := (n.primeFactorsList.map w).prod

  have primeWeightProduct_ge_one (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) (n : ℕ) : 1 ≤ primeWeightProduct w n := by
    unfold primeWeightProduct
    induction n.primeFactorsList with
    | nil => simp
    | cons p xs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (hw p) ih

  have primeWeightProduct_mul (w : ℕ → ℚ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      primeWeightProduct w (x*y) = primeWeightProduct w x * primeWeightProduct w y := by
    have h := ((Nat.perm_primeFactorsList_mul hx hy).map w).prod_eq
    simpa [primeWeightProduct] using h

  have primeWeightProduct_mono_dvd (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
      primeWeightProduct w x ≤ primeWeightProduct w y := by
    obtain ⟨k,rfl⟩ := hd
    rw [primeWeightProduct_mul w (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
    exact le_mul_of_one_le_right (zero_le_one.trans (primeWeightProduct_ge_one w hw x)) (primeWeightProduct_ge_one w hw k)

  have primeWeightProduct_prime (w : ℕ → ℚ) {p : ℕ} (hp : Nat.Prime p) : primeWeightProduct w p = w p := by
    simp [primeWeightProduct, Nat.primeFactorsList_prime hp]

  have primeWeightProduct_two_pow (w : ℕ → ℚ) (h2 : w 2 = 1) (a : ℕ) : primeWeightProduct w (2^a) = 1 := by
    simp [primeWeightProduct, Nat.prime_two.primeFactorsList_pow, h2]

  have primeWeightProduct_prod (w : ℕ → ℚ) (T : Finset ℕ) (f : ℕ → ℕ)
      (hp : ∀ q ∈ T, 0 < f q) :
      primeWeightProduct w (∏ q ∈ T, f q) = ∏ q ∈ T, primeWeightProduct w (f q) := by
    induction T using Finset.induction_on with
    | empty => simp [primeWeightProduct]
    | @insert q T hq ih =>
      have hpos (p : ℕ) (h : p ∈ T) := hp p (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hq, Finset.prod_insert hq,
        primeWeightProduct_mul w (hp q (Finset.mem_insert_self ..)).ne' (Finset.prod_pos hpos).ne', ih hpos]

  let potential (p : ℕ) : ℚ := if 2 < p then (p:ℚ)/((p:ℚ)-1) else 1

  let abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q

  let terminalFactor (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

  have potential_ge_one (p : ℕ) : 1 ≤ potential p := by
    unfold potential
    split
    · have hx : 2 < (p:ℚ) := by exact_mod_cast (show 2 < p by assumption)
      apply (le_div_iff₀ (by linarith)).mpr
      linarith
    · rfl

  have charge_eq {q : ℕ} (h : 2 < q) :
      abundance q * potential q = terminalFactor q := by
    have hq : (2:ℚ) < q := by exact_mod_cast h
    simp only [abundance, potential, if_pos h, terminalFactor]
    field_simp

  let terminalSet (T : Finset ℕ) : Finset ℕ := by
    classical
    exact T.filter fun q => ∃ k : ℕ, 1+q=2^k

  have mem_terminalSet {T : Finset ℕ} {q : ℕ} :
      q ∈ terminalSet T ↔ q ∈ T ∧ ∃ k : ℕ, 1+q=2^k := by
    classical
    simp [terminalSet]

  have weighted_residual_majorant (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) (hw2 : w 2 = 1)
      {a C : ℕ} {T : Finset ℕ} (hc : C ≠ 0) (hp : ∀ q ∈ T, Nat.Prime q ∧ q ≠ 2)
      (hd : shifts T ∣ 2^a*C*supportProd T)
      (hnon : ∀ q ∈ T, (¬∃ k : ℕ, 1+q = 2^k) →
        abundance q*w q ≤ primeWeightProduct w (1+q)) :
      (∏ q ∈ T, abundance q) ≤ primeWeightProduct w C *
        ∏ q ∈ terminalSet T, (abundance q*w q) := by
    classical
    let W := ∏ q ∈ T, w q
    have hW : 0 < W := Finset.prod_pos fun q _ => zero_lt_one.trans_le (hw q)
    let L := T.filter fun q => ∃ k : ℕ, 1+q=2^k
    let Z := ∏ q ∈ L, (abundance q*w q)
    have pos (q : ℕ) : 0 ≤ abundance q*w q :=
      mul_nonneg (by unfold abundance; positivity) (zero_le_one.trans (hw q))
    have hz : 0 ≤ Z := Finset.prod_nonneg fun q _ => pos q
    have point (q : ℕ) (hq : q ∈ T) :
        abundance q*w q ≤ primeWeightProduct w (1+q) *
          (if (∃ k : ℕ, 1+q=2^k) then abundance q*w q else 1) := by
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
    change (∏ q ∈ T, abundance q)*W ≤ (∏ q ∈ T, primeWeightProduct w (1+q))*Z at hpoint
    rw [← hsh] at hpoint
    have final := hpoint.trans (mul_le_mul_of_nonneg_right upper hz)
    have hcancel : (∏ q ∈ T, abundance q)*W ≤ (primeWeightProduct w C*Z)*W := by
      simpa only [mul_right_comm (primeWeightProduct w C) W Z] using final
    exact le_of_mul_le_mul_right hcancel hW

  have charge_le_at_floor {q r : ℕ} (hq : 2 < q) (hr : 2 < r)
      (hqr : 2*r ≤ 1+q) : abundance q*potential q ≤ potential r := by
    have hq' : (2:ℚ)<q := by exact_mod_cast hq
    have hr' : (2:ℚ)<r := by exact_mod_cast hr
    have hqr' : 2*(r:ℚ)≤1+q := by exact_mod_cast hqr
    simp only [abundance, potential, if_pos hq, if_pos hr]
    have hz : (q:ℚ)≠0 := by linarith
    field_simp
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith

  have abundance_times_support {T : Finset ℕ} (pos : ∀ q ∈ T, 0 < q) :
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

  have residual_ledger_of_known_core {P B L F : Finset ℕ} {d a b j u : ℕ}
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

  have residual_ledger_after_first {T : Finset ℕ} {a p u d C : ℕ}
      (mem : p∈T) (positive : 0<d) (shape : p+1=2^u*d) (div : d∣C)
      (ledger : shifts T∣2^a*C*supportProd T) :
      shifts (T.erase p)∣2^a*((C/d)*p)*supportProd (T.erase p) := by
    have numerator : (p+1)*shifts (T.erase p)=shifts T := by
      simpa only [shifts,Nat.add_comm 1] using Finset.mul_prod_erase T (fun r : ℕ => r+1) mem
    have denominator : p*supportProd (T.erase p)=supportProd T :=
      Finset.mul_prod_erase T (fun r : ℕ => r) mem
    have consume : d*shifts (T.erase p)∣shifts T := by
      refine ⟨2^u,?_⟩
      rw [←numerator,shape]
      ring
    have combined := consume.trans ledger
    have rearrange : 2^a*C*supportProd T=d*(2^a*((C/d)*p)*supportProd (T.erase p)) := by
      conv_lhs => rw [←Nat.div_mul_cancel div,←denominator]
      ring
    rw [rearrange] at combined
    exact Nat.dvd_of_mul_dvd_mul_left positive combined

  have budgeted_residual_tail {m a b : ℕ} {F T : Finset ℕ} (large : 128 ≤ m)
      (freePrime : ∀ r∈F, r.Prime) (prime : ∀ p∈T, p.Prime ∧ p≠2)
      (floor : ∀ p∈T, m≤p) (ledger : shifts T ∣ 2^a*(3^b*supportProd F)*supportProd T) :
      (∏ p∈T, abundance p) ≤ (terminalFactor m)^(F.card+b)*(2048/2047) := by
    classical
    let w (r : ℕ) := if r=2 then 1 else if r < m then terminalFactor m else potential r
    have mOne : 1 ≤ terminalFactor m := by
      have m' : (128:ℚ) ≤ m := by exact_mod_cast large
      unfold terminalFactor
      exact (one_le_div (by linarith)).mpr (by linarith)
    have one (r : ℕ) : 1 ≤ w r := by
      unfold w
      split_ifs
      · rfl
      · exact mOne
      · exact potential_ge_one r
    have potBound {r : ℕ} (hr : m≤r) : potential r ≤ terminalFactor m := by
      have lower : (128:ℚ) ≤ r := by exact_mod_cast (large.trans hr)
      have r2 : 2<r := by omega
      have toTerminal : potential r ≤ terminalFactor r := by
        simp only [potential, if_pos r2, terminalFactor]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      exact toTerminal.trans (B_anti (by omega) hr)
    have bound (r : ℕ) : w r ≤ terminalFactor m := by
      unfold w
      split_ifs with eq small
      · exact mOne
      · rfl
      · exact potBound (by omega)
    have wp2 : w 2=1 := by simp [w]
    have wpot (p : ℕ) (hp : p∈T) : w p=potential p := by
      simp [w,(prime p hp).2, Nat.not_lt.mpr (floor p hp)]
    have nonterminal (p : ℕ) (hp : p∈T) (hn : ¬∃ k : ℕ, 1+p=2^k) :
        abundance p*w p ≤ primeWeightProduct w (1+p) := by
      obtain ⟨r,rp,r2,div⟩ := odd_factor_of_shift hn
      have p2 : 2<p := by have := floor p hp; omega
      have term : terminalFactor p ≤ w r := by
        by_cases small : r < m
        · simp only [w,if_neg r2,if_pos small]
          exact B_anti (by omega) (floor p hp)
        · simp only [w,if_neg r2,if_neg small]
          rw [←charge_eq p2]
          apply charge_le_at_floor p2 (by have := rp.two_le; omega)
          exact child_size (prime p hp).1 (prime p hp).2 rp r2 div
      rw [wpot p hp,charge_eq p2]
      exact term.trans ((primeWeightProduct_prime w rp).symm.le.trans
        (primeWeightProduct_mono_dvd w one (by omega) div))
    have fpos : supportProd F ≠ 0 := (Finset.prod_pos fun p hp => (freePrime p hp).pos).ne'
    have budget : primeWeightProduct w (3^b*supportProd F) ≤ (terminalFactor m)^(F.card+b) := by
      rw [primeWeightProduct_mul w (by positivity) fpos]
      rw [show primeWeightProduct w (3^b) = (w 3)^b by
        simp [primeWeightProduct,Nat.prime_three.primeFactorsList_pow]]
      have support : primeWeightProduct w (supportProd F) ≤ (terminalFactor m)^F.card := by
        simp only [supportProd]
        rw [primeWeightProduct_prod w F (fun p => p) (fun p hp => (freePrime p hp).pos)]
        rw [←Finset.prod_const]
        exact Finset.prod_le_prod (fun p _ => zero_le_one.trans (primeWeightProduct_ge_one w one p))
          (fun p hp => (primeWeightProduct_prime w (freePrime p hp)).trans_le (bound p))
      rw [pow_add,mul_comm ((terminalFactor m)^F.card)]
      exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (one 3)) (bound 3) _)
        support (zero_le_one.trans (primeWeightProduct_ge_one w one _))
        (pow_nonneg (zero_le_one.trans mOne) _)
    have body := weighted_residual_majorant w one wp2 (mul_ne_zero (by positivity) fpos)
      prime ledger nonterminal
    let β (p : ℕ) := if m≤p then terminalFactor p else 1
    have beta_eq (p : ℕ) (hp : p∈terminalSet T) :
        abundance p*w p=β p := by
      have pT := (mem_terminalSet.mp hp).1
      rw [wpot p pT,charge_eq (by have := floor p pT; omega)]
      simp [β,floor p pT]
    have tail : (∏ p∈terminalSet T, (abundance p*w p)) ≤ 2048/2047 := by
      rw [Finset.prod_congr rfl beta_eq]
      have small (p : ℕ) (hp : p≤127) : β p=1 := by
        simp [β,show ¬ m ≤ p by omega]
      have c := mersenne_bound β (terminalSet T)
        (fun p hp => (prime p (mem_terminalSet.mp hp).1).1)
        (fun p hp => by simpa only [Nat.add_comm] using (mem_terminalSet.mp hp).2)
        (fun p hp => by
          have leP := floor p (mem_terminalSet.mp hp).1
          have h' : (128:ℚ) ≤ p := by exact_mod_cast (large.trans leP)
          simp only [β, if_pos leP,terminalFactor]
          exact ⟨div_pos (by linarith) (by linarith),le_rfl⟩)
        (by simp [small 3 (by decide),small 7 (by decide),small 31 (by decide),small 127 (by decide)])
      simpa [small 3 (by decide),small 7 (by decide),small 31 (by decide),small 127 (by decide)] using c
    apply body.trans
    exact mul_le_mul budget tail
      (Finset.prod_nonneg fun p hp => mul_nonneg (by unfold abundance; positivity)
        (zero_le_one.trans (one p))) (pow_nonneg (zero_le_one.trans mOne) _)

  let fortyThreeCore : Finset ℕ := {5,7,11,13,19,23,31,43,137,547}

  let fortyThreeFree : Finset ℕ := {13,19,31,43}

  have forty_three_residual_ledger {a : ℕ} {P : Finset ℕ} (sub : fortyThreeCore⊆P)
      (ledger : shifts P∣2^a*3^6*supportProd (P.erase 547)) :
      shifts (P\fortyThreeCore)∣2^a*(3^2*supportProd fortyThreeFree)*supportProd (P\fortyThreeCore) := by
    exact residual_ledger_of_known_core (B:=fortyThreeCore) (L:={5,7,11,23,137})
      (u:=4) (j:=22) sub (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide +kernel) ledger

  have forty_three_residual_lower {P : Finset ℕ} (sub : fortyThreeCore⊆P)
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

  have odd_part_divides_free {a C p : ℕ} {R : Finset ℕ}
      (prime : ∀ r∈R, r.Prime ∧ r≠2) (mem : p∈R) (least : ∀ r∈R, p≤r)
      (ledger : shifts R ∣ 2^a*C*supportProd R) : ordCompl[2] (p+1) ∣ C := by
    have cop : Nat.Coprime (p+1) (supportProd R) := Nat.Coprime.prod_right fun r hr => by
      have no : ¬r∣p+1 := by
        intro div
        have h := two_mul_le (prime r hr).1 (prime r hr).2 (prime p mem).1 (prime p mem).2 div
        have le := least r hr
        have lo := (prime p mem).1.two_le
        omega
      exact ((prime r hr).1.coprime_iff_not_dvd.mpr no).symm
    have pShift : p+1∣shifts R := by
      simpa only [shifts,Nat.add_comm 1] using Finset.dvd_prod_of_mem (fun r => r+1) mem
    have into : p+1∣2^a*C := cop.dvd_of_dvd_mul_right (pShift.trans ledger)
    have notTwo := Nat.not_dvd_ordCompl Nat.prime_two (show p+1≠0 by omega)
    have clean := (Nat.prime_two.coprime_iff_not_dvd.mpr notTwo).symm.pow_right a
    exact clean.dvd_of_dvd_mul_left ((Nat.ordCompl_dvd (p+1) 2).trans into)

  have forty_three_least_residual {a : ℕ} {P : Finset ℕ} (sub : fortyThreeCore⊆P)
      (prime : ∀ p∈P, p.Prime ∧ 3<p) (no17 : 17∉P) (no37 : 37∉P)
      (ledger : shifts P∣2^a*3^6*supportProd (P.erase 547))
      (low : 2^256*4374*supportProd P≤(2^256+1)*2188*shifts P) :
      let R := P\fortyThreeCore
      ∃ p∈R, (∀ r∈R, p≤r) ∧ p∈({47,61,71,103,113,127,151,191}:Finset ℕ) := by
    let R := P\fortyThreeCore
    have rPrime (p : ℕ) (hp : p∈R) : p.Prime ∧ p≠2 := by
      have v := prime p (Finset.mem_sdiff.mp hp).1
      exact ⟨v.1, by have := v.2; omega⟩
    have hLedger := forty_three_residual_ledger sub ledger
    have lower := forty_three_residual_lower sub (fun p hp => (prime p hp).1) low
    have existsSmall : ∃ p∈R, p<209 := by
      by_contra! absent
      have bound := budgeted_residual_tail (m:=209) (by decide) (F:=fortyThreeFree)
        (by decide +kernel) rPrime absent hLedger
      have gap : (terminalFactor 209)^((fortyThreeFree.card)+2)*(2048/2047) <
          ((2:ℚ)^256*4374*218485973801095)/(((2:ℚ)^256+1)*2188*412148815626240) := by
        decide +kernel
      exact (not_lt_of_ge lower) (bound.trans_lt gap)
    obtain ⟨q,hq,qsmall⟩ := existsSmall
    have nonempty : R.Nonempty := ⟨q,hq⟩
    let p := R.min' nonempty
    have mem := Finset.min'_mem R nonempty
    have least (r : ℕ) (hr : r∈R) : p≤r := Finset.min'_le R r hr
    have small : p<209 := (least q hq).trans_lt qsmall
    have d := odd_part_divides_free rPrime mem least hLedger
    have table : ∀ i : Fin 209, i.val.Prime → 3 < i.val → i.val∉fortyThreeCore → i.val≠17 → i.val≠37 →
        ordCompl[2] (i.val+1) ∣ 3^2*supportProd fortyThreeFree →
        i.val∈({47,61,71,103,113,127,151,191}:Finset ℕ) := by decide +kernel
    have pP := (Finset.mem_sdiff.mp mem).1
    exact ⟨p,mem,least,table ⟨p,small⟩ (rPrime p mem).1 (prime p pP).2
      (Finset.mem_sdiff.mp mem).2 (fun h => no17 (h ▸ pP)) (fun h => no37 (h ▸ pP)) d⟩

  have forty_three_next_ledger {a p : ℕ} {R : Finset ℕ} (pr : ∀ r∈R, r.Prime ∧ r≠2)
      (mem : p∈R) (least : ∀ r∈R, p≤r)
      (ledger : shifts R∣2^a*2963259*supportProd R) :
      shifts (R.erase p)∣2^a*((2963259/(ordCompl[2] (p+1)))*p)*supportProd (R.erase p) := by
    have div := odd_part_divides_free pr mem least ledger
    have pos : 0<ordCompl[2] (p+1) := Nat.pos_of_dvd_of_pos div (by decide)
    apply residual_ledger_after_first (u:=(p+1).factorization 2) mem pos _ div ledger
    exact (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm

  obtain ⟨a, ledgerRaw⟩ := hLedger
  have ledger : shifts P∣2^a*3^6*supportProd (P.erase 547) := by
    simpa only [shifts,supportProd,Nat.add_comm 1] using ledgerRaw
  have close' : 2^256*4374*supportProd P≤(2^256+1)*2188*shifts P := by
    simpa only [shifts,supportProd,Nat.add_comm 1] using close
  have strict' : 2188*shifts P<4374*supportProd P := by
    simpa only [shifts,supportProd,Nat.add_comm 1] using strict
  obtain ⟨p,hp,least,choices⟩ :=
    forty_three_least_residual contains prime no17 no37 ledger close'
  let R := P\fortyThreeCore
  let T := R.erase p
  have hpR : p∈R := hp
  have rt (r : ℕ) (hr : r∈R) : r.Prime ∧ r≠2 := by
    have v := prime r (Finset.mem_sdiff.mp hr).1
    exact ⟨v.1, by have := v.2; omega⟩
  have rLedger : shifts R∣2^a*2963259*supportProd R := by
    have v := forty_three_residual_ledger contains ledger
    have eq : 3^2*supportProd fortyThreeFree=2963259 := by decide +kernel
    change shifts R∣2^a*(3^2*supportProd fortyThreeFree)*supportProd R at v
    rwa [eq] at v
  have nextLedger := forty_three_next_ledger rt hpR least rLedger
  have tprime (r : ℕ) (hr : r∈T) : r.Prime ∧ p<r ∧
      r∉({5,7,11,13,17,19,23,31,37,43,137,547}:Finset ℕ) := by
    have rR := Finset.mem_of_mem_erase hr
    have data := Finset.mem_sdiff.mp rR
    have rl := least r rR
    have ne := Finset.ne_of_mem_erase hr
    have n17 : r≠17 := fun e => no17 (e ▸ data.1)
    have n37 : r≠37 := fun e => no37 (e ▸ data.1)
    refine ⟨(rt r rR).1,by omega,?_⟩
    intro present
    simp only [Finset.mem_insert,Finset.mem_singleton] at present
    rcases present with h|h|h|h|h|h|h|h|h|h|h|h <;>
      first | exact n17 h | exact n37 h | exact data.2 (by simp [fortyThreeCore,h])
  have topNum : shifts R*shifts fortyThreeCore=shifts P := Finset.prod_sdiff (f:=fun r=>1+r) contains
  have topDen : supportProd R*supportProd fortyThreeCore=supportProd P :=
    Finset.prod_sdiff (f:=fun r=>r) contains
  have rNum : (p+1)*shifts T=shifts R := by
    simpa only [T,shifts,Nat.add_comm 1] using Finset.mul_prod_erase R (fun r : ℕ => r+1) hpR
  have rDen : p*supportProd T=supportProd R := Finset.mul_prod_erase R (fun r : ℕ => r) hpR
  have baseNum : shifts fortyThreeCore=412148815626240 := by decide +kernel
  have baseDen : supportProd fortyThreeCore=218485973801095 := by decide +kernel
  rw [←topNum,←topDen,baseNum,baseDen,←rNum,←rDen] at strict' close'
  have hi : 8388608*(p+1)*shifts T<8889777*p*supportProd T := by
    apply Nat.lt_of_mul_lt_mul_left (a:=107500744890)
    convert strict' using 1 <;> ring
  have lo : 2^256*8889777*p*supportProd T≤(2^256+1)*8388608*(p+1)*shifts T := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<107500744890)
    convert close' using 1 <;> ring
  have branch : p∈({47,71,113,191}:Finset ℕ) ∨ p∈({61,103,127,151}:Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at choices
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hi' : 8388608*(p+1)*(∏ r∈T, (r+1))<8889777*p*(∏ r∈T,r) := by
    simpa only [shifts,supportProd,Nat.add_comm 1] using hi
  have lo' : 2^256*8889777*p*(∏ r∈T,r)≤(2^256+1)*8388608*(p+1)*(∏ r∈T, (r+1)) := by
    simpa only [shifts,supportProd,Nat.add_comm 1] using lo
  rcases branch with spent | kept
  · have cap : (2963259/(ordCompl[2] (p+1)))*p = (if p=47 then 46424391 else if p=71 then 23376821 else if p=113 then 5874531 else 188660823) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at spent
      rcases spent with rfl|rfl|rfl|rfl <;> decide +kernel
    apply h1 p T spent tprime _ hi' lo'
    refine ⟨a,?_⟩
    simpa only [cap,shifts,supportProd,Nat.add_comm 1] using nextLedger
  · have cap : (2963259/(ordCompl[2] (p+1)))*p = (if p=61 then 5830929 else if p=103 then 23478129 else if p=127 then 376333893 else 23550111) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at kept
      rcases kept with rfl|rfl|rfl|rfl <;> decide +kernel
    apply h2 p T kept tprime _ hi' lo'
    refine ⟨a,?_⟩
    simpa only [cap,shifts,supportProd,Nat.add_comm 1] using nextLedger

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H4_R1
