import OMAStatements.S_oeis_a290515

namespace OMA.A290515Certificate

open OMA.S_oeis_a290515

lemma odd_gap_endpoints {a d : ℕ} (hd : Odd d) (hsize : 9 ≤ d)
    (ha : IsPPowOrOne a) (hb : IsPPowOrOne (a+d))
    (hgap : ∀ b : ℕ, a < b → b < a+d → ¬ IsPPowOrOne b) :
    ∃ k q j : ℕ, 3 ≤ k ∧ q.Prime ∧ 0 < j ∧ Odd q ∧
      ((a = 2^k ∧ a+d = q^j) ∨ (a = q^j ∧ a+d = 2^k)) := by
  have ha8 : 8 ≤ a := by
    by_contra! h
    exact hgap 8 h (by omega) (Or.inr ((isPrimePow_nat_iff 8).mpr
      ⟨2, 3, Nat.prime_two, by decide, rfl⟩))
  have hb8 : 8 ≤ a+d := by omega
  obtain ⟨p, i, hp, hi, hpi⟩ := (isPrimePow_nat_iff a).mp (ha.resolve_left (by omega))
  obtain ⟨r, l, hr, hl, hrl⟩ := (isPrimePow_nat_iff (a+d)).mp (hb.resolve_left (by omega))
  have exp_bound {k : ℕ} (h : 8 ≤ 2^k) : 3 ≤ k := by
    by_contra! hsmall
    interval_cases k <;> norm_num at h
  rcases hd with ⟨v, hv⟩
  rcases hp.eq_two_or_odd' with rfl | hpodd <;>
    rcases hr.eq_two_or_odd' with rfl | hrodd
  · have ha2 : 2 ∣ a := hpi ▸ dvd_pow_self 2 hi.ne'
    have hb2 : 2 ∣ a+d := hrl ▸ dvd_pow_self 2 hl.ne'
    omega
  · exact ⟨i, r, l, exp_bound (hpi ▸ ha8), hr, hl, hrodd, Or.inl ⟨hpi.symm, hrl.symm⟩⟩
  · exact ⟨l, p, i, exp_bound (hrl ▸ hb8), hp, hi, hpodd, Or.inr ⟨hpi.symm, hrl.symm⟩⟩
  · obtain ⟨x, hx⟩ := hpodd.pow (n := i)
    obtain ⟨y, hy⟩ := hrodd.pow (n := l)
    omega

def d : ℕ := 410953406619346460716019117461651

def plusPrimes : List ℕ := [3, 5, 13, 17, 37, 41, 97, 109, 241, 331, 673, 1321]

def minusPrimes : List ℕ := [3, 7, 11, 17, 19, 31, 37, 41, 73, 97, 109, 151, 241, 331, 673, 1321]

lemma reduceExponent {q k : ℕ} (hq : 2^720 ≡ 1 [MOD q]) :
    2^k ≡ 2^(k%720) [MOD q] := by
  have h := (hq.pow (k / 720)).mul_right (2^(k % 720))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h
  exact h

def good (q : ℕ) : Bool := decide q.Prime && decide (2^720 ≡ 1 [MOD q])

-- Every exponent class has a prime divisor for each orientation of the gap.
lemma plusTable :
    (List.range 720).all (fun r => plusPrimes.any (fun q =>
      good q && decide ((2^r+d) % q = 0))) = true := by decide +kernel

lemma minusTable :
    (List.range 720).all (fun r => minusPrimes.any (fun q =>
      good q && decide (2^r ≡ d [MOD q]))) = true := by decide +kernel

lemma plusCover (k : ℕ) : ∃ q ∈ plusPrimes, q.Prime ∧ q ∣ 2^k+d := by
  obtain ⟨q,hq,h⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp plusTable (k%720) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨q,hq,h.1.1, Nat.dvd_of_mod_eq_zero ?_⟩
  calc
    (2^k+d)%q = (2^(k%720)+d)%q := (reduceExponent (k := k) h.1.2).add_right d
    _ = 0 := h.2

lemma minusCover (k : ℕ) : ∃ q ∈ minusPrimes, q.Prime ∧ 2^k ≡ d [MOD q] := by
  obtain ⟨q,hq,h⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp minusTable (k%720) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨q, hq, h.1.1, (reduceExponent h.1.2).trans h.2⟩

lemma periodic {s b h m : ℕ} (hh : s * b ^ h ≡ s [MOD m]) (k : ℕ) :
    s * b ^ k ≡ s * b ^ (k % h) [MOD m] := by
  have aux (j : ℕ) : s * (b ^ h) ^ j ≡ s [MOD m] := by
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      rw [pow_succ, ← Nat.mul_assoc]
      exact (ih.mul_right _).trans hh
  calc s * b ^ k = (s * (b ^ h) ^ (k / h)) * b ^ (k % h) := by
         rw [← pow_mul, Nat.mul_assoc, ← pow_add, Nat.add_comm (h * (k / h)), Nat.mod_add_div]
       _ ≡ s * b ^ (k % h) [MOD m] := (aux _).mul_right _

-- Each mask marks residues of the power-of-two side of its equation modulo 632.
-- The two tables below verify membership and exclusion independently.
def mask (plus : Bool) : ℕ :=
  if plus then 33325798898978071627136278370898565314076858001645225890826358072440540705821455217255099004860776222323942912303929078818451645227208324332873623991301535397509781596415925919680512 else 1062276049197447375967266615789619159109815049507599004080469799348803755323144750395614722519845518184473687942437409744017569742526257558448352807580013819745434956728469641349890304

def twoVal (plus : Bool) (r : ℕ) : ℕ := if plus then 8*2^r+d else 8*2^r
def primeVal (plus : Bool) (q j : ℕ) : ℕ := if plus then q^j else q^j+d

def checkQ (plus : Bool) (q : ℕ) : Bool :=
  (q^78 % 632 == 1) &&
  (List.range 78).all fun s => ! (mask plus).testBit (primeVal plus q s % 632)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma table :
    plusPrimes.all (checkQ true) = true ∧ minusPrimes.all (checkQ false) = true := by
  decide +kernel

lemma tableTwo (side : Bool) :
    (List.range 39).all (fun r => (mask side).testBit (twoVal side r % 632)) = true := by
  cases side <;> decide +kernel

lemma endpointsMod {q k j : ℕ} (hk : 3 ≤ k) (side : Bool)
    (hmem : q ∈ (if side then plusPrimes else minusPrimes)) :
    ¬ (if side then 2^k+d ≡ q^j [MOD 632] else 2^k ≡ q^j+d [MOD 632]) := by
  have hg : checkQ side q = true := by
    cases side with
    | false => exact List.all_eq_true.mp table.2 _ hmem
    | true => exact List.all_eq_true.mp table.1 _ hmem
  unfold checkQ at hg
  obtain ⟨hper,hr⟩ := Bool.and_eq_true_iff.mp hg
  have hp : q^78 ≡ 1 [MOD 632] := by simpa [Nat.ModEq] using hper
  have hq : q^j ≡ q^(j%78) [MOD 632] :=
    by simpa using periodic (s:=1) (by simpa using hp : 1 * q^78 ≡ 1 [MOD 632]) j
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  have htwo : 2^(3+i) ≡ 8*2^(i%39) [MOD 632] := by
    rw [pow_add]; exact periodic (by decide : 8 * 2^39 ≡ 8 [MOD 632]) i
  have rm : i%39 ∈ List.range 39 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have sm : j%78 ∈ List.range 78 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have ht := List.all_eq_true.mp (tableTwo side) _ rm
  have hs := List.all_eq_true.mp hr _ sm
  have diff : ¬ twoVal side (i%39) ≡ primeVal side q (j%78) [MOD 632] := by
    intro eqmod
    unfold Nat.ModEq at eqmod
    rw [eqmod] at ht
    simp [ht] at hs
  cases side with
  | false =>
    intro he
    apply diff
    change 8*2^(i%39) ≡ q^(j%78)+d [MOD 632]
    apply htwo.symm.trans
    change 2^(3+i) ≡ q^j+d [MOD 632] at he
    exact he.trans (hq.add_right d)
  | true =>
    intro he
    apply diff
    change 8*2^(i%39)+d ≡ q^(j%78) [MOD 632]
    apply (htwo.add_right d).symm.trans
    change 2^(3+i)+d ≡ q^j [MOD 632] at he
    exact he.trans hq

/-- The covering argument also excludes a full arithmetic progression. -/
def period : ℕ := 1191387857712525997516179926498760

def gapAt (t : ℕ) := d + t * period

lemma gapAt_mod (t : ℕ) {q : ℕ} (h : q ∣ period) :
    gapAt t ≡ d [MOD q] := by
  have hz : t * period ≡ 0 [MOD q] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h t)
  simpa [gapAt] using hz.add_left d

lemma all_period :
    plusPrimes.all (fun q => decide (q ∣ period)) = true ∧
    minusPrimes.all (fun q => decide (q ∣ period)) = true := by decide +kernel

lemma missing_gap_progression (t : ℕ) :
    ¬ ∃ a : ℕ, IsPPowOrOne a ∧ IsPPowOrOne (a + gapAt t) ∧
      ∀ b : ℕ, a < b → b < a + gapAt t → ¬ IsPPowOrOne b := by
  intro ⟨a,ha,hb,hbt⟩
  have hd : Odd (gapAt t) := by
    unfold gapAt period d
    exact ⟨205476703309673230358009558730825 + t * 595693928856262998758089963249380, by omega⟩
  have hsize : 9 ≤ gapAt t := by
    unfold gapAt d
    omega
  have h632 := gapAt_mod t (q:=632) (by decide)
  obtain ⟨k,p,j,hk,hp,_,_,har⟩ := odd_gap_endpoints hd hsize ha hb hbt
  rcases har with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have eqn : 2^k + gapAt t = p^j := h1 ▸ h2
    obtain ⟨q,hq,qp,qd⟩ := plusCover k
    have hqM := of_decide_eq_true (List.all_eq_true.mp all_period.1 _ hq)
    have d1 : p^j ≡ 0 [MOD q] := by
      rw [← eqn]
      exact ((gapAt_mod t hqM).add_left _).trans (Nat.modEq_zero_iff_dvd.mpr qd)
    have eqp := (Nat.prime_dvd_prime_iff_eq qp hp).mp (qp.dvd_of_dvd_pow (Nat.modEq_zero_iff_dvd.mp d1))
    subst q
    apply endpointsMod (j:=j) hk true hq
    change 2^k+d ≡ p^j [MOD 632]
    rw [← eqn]; exact h632.symm.add_left _
  · have eqn : p^j + gapAt t = 2^k := h1 ▸ h2
    obtain ⟨q,hq,qp,hpow⟩ := minusCover k
    have hqM := of_decide_eq_true (List.all_eq_true.mp all_period.2 _ hq)
    rw [← eqn] at hpow
    have d1 : p^j ≡ 0 [MOD q] := Nat.ModEq.add_right_cancel' (gapAt t)
      (by simpa using hpow.trans (gapAt_mod t hqM).symm)
    have eqp := (Nat.prime_dvd_prime_iff_eq qp hp).mp (qp.dvd_of_dvd_pow (Nat.modEq_zero_iff_dvd.mp d1))
    subst q
    apply endpointsMod (j:=j) hk false hq
    change 2^k ≡ p^j+d [MOD 632]
    rw [← eqn]; exact h632.add_left _

end OMA.A290515Certificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290515.main) := by
  intro h
  exact OMA.A290515Certificate.missing_gap_progression 0 (h _ (by decide))
