import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! A finite search for the smallest prime when the factor 127 has a specified supplier. -/

namespace OMA.Erdos1052SmallSupplier

open Finset

private abbrev cost (r : ℕ) := (r + 1).factorization 3

private def used (r : ℕ) : Finset ℕ := ((r + 1).primeFactors.erase 2).erase 3

private theorem mem_used {r c : ℕ} :
    c ∈ used r ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ r + 1 := by
  simp only [used, mem_erase, Nat.mem_primeFactors]
  tauto

-- The shift factorization follows `OMA.ElevenPartitionBridge.candidate_shape`
-- from the merged proof of the preceding H1.
private theorem shift_shape {r : ℕ} (sq : ∀ c ∈ used r, ¬ c ^ 2 ∣ r + 1) :
    r + 1 = 2 ^ (r + 1).factorization 2 * 3 ^ cost r * ∏ c ∈ used r, c := by
  let f := fun c : ℕ => c ^ (r + 1).factorization c
  have sub : (r + 1).primeFactors ⊆ insert 2 (insert 3 (used r)) := by
    intro c hc
    by_cases h2 : c = 2
    · simp [h2]
    by_cases h3 : c = 3
    · simp [h3]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨h3, mem_erase.mpr ⟨h2, hc⟩⟩))
  have full : ∏ c ∈ (r + 1).primeFactors, f c = ∏ c ∈ insert 2 (insert 3 (used r)), f c := by
    apply prod_subset sub
    intro c _ hc
    have hz : (r + 1).factorization c = 0 := Finsupp.notMem_support_iff.mp hc
    simp [f, hz]
  have once : ∏ c ∈ used r, f c = ∏ c ∈ used r, c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨hp, _, _, hd⟩ := mem_used.mp hc
    have hn : r + 1 ≠ 0 := Nat.succ_ne_zero _
    have pos := hp.factorization_pos_of_dvd hn hd
    have lt := lt_of_not_ge (fun h => sq c hc ((hp.pow_dvd_iff_le_factorization hn).mpr h))
    simp [f, show (r + 1).factorization c = 1 by omega]
  calc
    r + 1 = ∏ c ∈ (r + 1).primeFactors, f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c ∈ insert 2 (insert 3 (used r)), f c := full
    _ = _ := by
      rw [prod_insert (by simp [used]), prod_insert (by simp [used]), once]
      simp only [f, cost, mul_assoc]

-- O contains the available shift divisors from outside the residual set R.
private structure State (O R : Finset ℕ) (b : ℕ) : Prop where
  primes : ∀ r ∈ R, 127 < r ∧ r.Prime
  disjoint : Disjoint O R
  closed : ∀ r ∈ R, used r ⊆ O ∪ R
  unique : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (used r) (used s)
  square : ∀ r ∈ R, ∀ c ∈ used r, ¬ c ^ 2 ∣ r + 1
  budget : ∑ r ∈ R, cost r ≤ b

private theorem State.cost_le {O R : Finset ℕ} {b r : ℕ} (st : State O R b) (hr : r ∈ R) :
    cost r ≤ b :=
  (single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hr).trans st.budget

private theorem State.least_used {O R : Finset ℕ} {b r : ℕ} (st : State O R b) (hr : r ∈ R)
    (least : ∀ s ∈ R, r ≤ s) : used r ⊆ O := by
  intro c hc
  rcases mem_union.mp (st.closed r hr hc) with ho | hR
  · exact ho
  · obtain ⟨hp, h2, _, hd⟩ := mem_used.mp hc
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hp h2
      (st.primes r hr).2 (by have := (st.primes r hr).1; omega) hd
    have := least c hR
    have := (st.primes c hR).1
    omega

private theorem State.erase {O R : Finset ℕ} {b r : ℕ} (st : State O R b) (hr : r ∈ R) :
    State (insert r (O \ used r)) (R.erase r) (b - cost r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun s hs => st.primes s (mem_of_mem_erase hs)
  · apply disjoint_left.mpr
    intro c hc hR
    rcases mem_insert.mp hc with rfl | hc
    · exact (mem_erase.mp hR).1 rfl
    · exact disjoint_left.mp st.disjoint (mem_sdiff.mp hc).1 (mem_of_mem_erase hR)
  · intro s hs c hc
    have hsR := mem_of_mem_erase hs
    rcases mem_union.mp (st.closed s hsR hc) with ho | ht
    · apply mem_union_left
      apply mem_insert_of_mem
      refine mem_sdiff.mpr ⟨ho, ?_⟩
      exact fun he => disjoint_left.mp
        (st.unique s hsR r hr (mem_erase.mp hs).1) hc he
    · by_cases he : c = r
      · exact mem_union_left _ (he ▸ mem_insert_self _ _)
      · exact mem_union_right _ (mem_erase.mpr ⟨he, ht⟩)
  · exact fun s hs t ht => st.unique s (mem_of_mem_erase hs) t (mem_of_mem_erase ht)
  · exact fun s hs => st.square s (mem_of_mem_erase hs)
  · have h := st.budget
    rw [← add_sum_erase R cost hr] at h
    omega

private theorem pure_shift {r : ℕ} (hu : used r = ∅) (hb : cost r = 0) :
    r + 1 = 2 ^ (r + 1).factorization 2 := by
  simpa [hu, hb] using shift_shape (r := r) (by simp [hu])

private theorem pure_large {r : ℕ} (hr : 127 < r) (hp : r.Prime)
    (hu : used r = ∅) (hcost : cost r = 0) : 8192 ≤ r + 1 := by
  have he := pure_shift hu hcost
  let k := (r + 1).factorization 2
  change r + 1 = 2 ^ k at he
  have h8 : 8 ≤ k := by
    by_contra! h
    have hb : (2 : ℕ) ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← he] at hb
    norm_num at hb
    omega
  by_cases hk : 13 ≤ k
  · rw [he]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  · have hk' : k ≤ 12 := by omega
    have bad : r = 255 ∨ r = 511 ∨ r = 1023 ∨ r = 2047 ∨ r = 4095 := by
      interval_cases k <;> norm_num at he <;> omega
    rcases bad with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

private def weight (r : ℕ) : ℚ := 1 + 1 / (r : ℚ)

private def mass (R : Finset ℕ) : ℚ := ∏ r ∈ R, weight r

private def reciprocalSum (R : Finset ℕ) : ℚ := ∑ r ∈ R, 1 / (r : ℚ)

private def slotCharge (floor c : ℕ) : ℚ :=
  2 / max ((floor : ℚ) - 1) (2 * ((c : ℚ) - 1))

private def threeCharge (floor : ℕ) : ℚ := 2 / ((floor : ℚ) - 1)

private def pureCharge (z : ℕ) : ℚ := 4 / ((z : ℚ) - 2)

private def reserve (floor z b : ℕ) (O : Finset ℕ) : ℚ :=
  pureCharge z + (b : ℚ) * threeCharge floor + ∑ c ∈ O, slotCharge floor c

private theorem slot_nonneg {floor : ℕ} (h : 2 ≤ floor) (c : ℕ) :
    0 ≤ slotCharge floor c := by
  have hf : (2 : ℚ) ≤ floor := by exact_mod_cast h
  exact div_nonneg (by norm_num) ((by linarith : 0 ≤ (floor : ℚ) - 1).trans (le_max_left _ _))

private theorem three_nonneg {floor : ℕ} (h : 2 ≤ floor) : 0 ≤ threeCharge floor := by
  have hf : (2 : ℚ) ≤ floor := by exact_mod_cast h
  exact div_nonneg (by norm_num) (by linarith)

private theorem pure_nonneg {z : ℕ} (h : 3 ≤ z) : 0 ≤ pureCharge z := by
  have hz : (3 : ℚ) ≤ z := by exact_mod_cast h
  exact div_nonneg (by norm_num) (by linarith)

private theorem self_charge {floor r : ℕ} (hf : 2 ≤ floor) (hr : floor ≤ r) :
    1 / (r : ℚ) + slotCharge floor r ≤ 2 / ((r : ℚ) - 1) := by
  have hf' : (2 : ℚ) ≤ floor := by exact_mod_cast hf
  have hr' : (floor : ℚ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℚ) < (r : ℚ) - 1 := by linarith
  have hmax : (floor : ℚ) - 1 ≤ 2 * ((r : ℚ) - 1) := by linarith
  have hrec : 1 / (r : ℚ) ≤ 1 / ((r : ℚ) - 1) :=
    div_le_div_of_nonneg_left (by norm_num) hd (by linarith)
  rw [slotCharge, max_eq_right hmax]
  calc
    _ ≤ 1 / ((r : ℚ) - 1) + 2 / (2 * ((r : ℚ) - 1)) :=
      add_le_add hrec (le_refl _)
    _ = _ := by field_simp; ring

private theorem predecessor_charge {floor r c : ℕ} (hf : 2 ≤ floor) (hr : floor ≤ r)
    (hc : 2 * c ≤ r + 1) : 2 / ((r : ℚ) - 1) ≤ slotCharge floor c := by
  have hf' : (2 : ℚ) ≤ floor := by exact_mod_cast hf
  have hr' : (floor : ℚ) ≤ r := by exact_mod_cast hr
  have hc' : (2 : ℚ) * c ≤ (r : ℚ) + 1 := by exact_mod_cast hc
  apply div_le_div_of_nonneg_left (by norm_num)
  · exact (by linarith : 0 < (floor : ℚ) - 1).trans_le (le_max_left _ _)
  · exact max_le (by linarith) (by linarith)

private theorem root_charge {floor r : ℕ} (hf : 2 ≤ floor) (hr : floor ≤ r) :
    2 / ((r : ℚ) - 1) ≤ threeCharge floor := by
  have hf' : (2 : ℚ) ≤ floor := by exact_mod_cast hf
  have hr' : (floor : ℚ) ≤ r := by exact_mod_cast hr
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

private theorem doubling_charge {z r : ℕ} (hz : 3 ≤ z) (hr : z ≤ r + 1) :
    2 / ((r : ℚ) - 1) + pureCharge (2 * z) ≤ pureCharge z := by
  have hz' : (3 : ℚ) ≤ z := by exact_mod_cast hz
  have hr' : (z : ℚ) ≤ (r : ℚ) + 1 := by exact_mod_cast hr
  have hd : (0 : ℚ) < (z : ℚ) - 2 := by linarith
  have ha : 2 / ((r : ℚ) - 1) ≤ 2 / ((z : ℚ) - 2) :=
    div_le_div_of_nonneg_left (by norm_num) hd (by linarith)
  have hb : pureCharge (2 * z) ≤ 2 / ((z : ℚ) - 2) := by
    unfold pureCharge
    push_cast
    calc
      _ ≤ 4 / (2 * ((z : ℚ) - 2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      _ = _ := by field_simp; ring
  calc
    _ ≤ 2 / ((z : ℚ) - 2) + 2 / ((z : ℚ) - 2) := add_le_add ha hb
    _ = _ := by unfold pureCharge; ring

private theorem pure_spacing {r s : ℕ} (hrs : r < s) (hr : used r = ∅) (hbr : cost r = 0)
    (hs : used s = ∅) (hbs : cost s = 0) : 2 * (r + 1) ≤ s + 1 := by
  have er := pure_shift hr hbr
  have es := pure_shift hs hbs
  have hlt : (r + 1).factorization 2 < (s + 1).factorization 2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    rw [← er, ← es]
    omega
  have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt hlt)
  rw [pow_succ, ← er, ← es] at h
  omega

-- Each odd prime other than 3 can pay for at most one later prime. A pure
-- power of 2 uses the separate reserve for shifts that double at each step.
private theorem sum_bound {R O : Finset ℕ} {floor z b : ℕ} (st : State O R b)
    (hf : 2 ≤ floor) (hz : 3 ≤ z) (hfloor : ∀ r ∈ R, floor ≤ r)
    (hpure : ∀ r ∈ R, used r = ∅ → cost r = 0 → z ≤ r + 1) :
    reciprocalSum R ≤ reserve floor z b O := by
  induction R using Finset.strongInductionOn generalizing O b z
  rename_i R ih
  by_cases hR : R.Nonempty
  · let r := R.min' hR
    have hr : r ∈ R := min'_mem R hR
    have least : ∀ s ∈ R, r ≤ s := fun s hs => min'_le R s hs
    have hu := st.least_used hr least
    have hd : r ∉ O \ used r :=
      fun h => disjoint_left.mp st.disjoint (mem_sdiff.mp h).1 hr
    have hs := self_charge hf (hfloor r hr)
    have hb := st.cost_le hr
    have hbudget : ((b - cost r : ℕ) : ℚ) * threeCharge floor ≤ (b : ℚ) * threeCharge floor :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le b (cost r)) (three_nonneg hf)
    have hsplit := sum_sdiff (f := slotCharge floor) hu
    have combine_tail (w : ℕ) (hw : 3 ≤ w)
        (hwp : ∀ s ∈ R.erase r, used s = ∅ → cost s = 0 → w ≤ s + 1)
        (pay : 1 / (r : ℚ) + slotCharge floor r + pureCharge w +
              ((b - cost r : ℕ) : ℚ) * threeCharge floor ≤
            pureCharge z + (b : ℚ) * threeCharge floor + ∑ c ∈ used r, slotCharge floor c) :
        reciprocalSum R ≤ reserve floor z b O := by
      have htail := ih _ (erase_ssubset hr) (st.erase hr) hw
        (fun s hs => hfloor s (mem_of_mem_erase hs)) hwp
      rw [reserve, sum_insert hd] at htail
      unfold reciprocalSum at htail ⊢
      rw [← add_sum_erase R (fun s : ℕ => 1 / (s : ℚ)) hr, reserve, ← hsplit]
      linarith only [pay, htail]
    by_cases hemp : used r = ∅
    · by_cases hcost : cost r = 0
      · apply combine_tail (2 * z) (by omega)
        · intro s hs hsu hsc
          have hrs := lt_of_le_of_ne (least s (mem_of_mem_erase hs)) (mem_erase.mp hs).1.symm
          exact (Nat.mul_le_mul_left 2 (hpure r hr hemp hcost)).trans
            (pure_spacing hrs hemp hcost hsu hsc)
        · have hpay := (add_le_add hs (le_refl (pureCharge (2 * z)))).trans (doubling_charge hz (hpure r hr hemp hcost))
          simp only [hemp, sum_empty, add_zero, hcost, Nat.sub_zero]
          exact add_le_add hpay (le_refl _)
      · apply combine_tail z hz (fun s hs => hpure s (mem_of_mem_erase hs))
        have hcast : ((b - cost r : ℕ) : ℚ) + 1 ≤ (b : ℚ) := by
          exact_mod_cast (show b - cost r + 1 ≤ b by omega)
        have hpay := mul_le_mul_of_nonneg_right hcast (three_nonneg hf)
        have hc := hs.trans (root_charge hf (hfloor r hr))
        simp only [hemp, sum_empty, add_zero]
        linarith only [hc, hpay]
    · obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.mpr hemp
      obtain ⟨hcprime, hc2, _, hcd⟩ := mem_used.mp hc
      have hg := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hcprime hc2
        (st.primes r hr).2 (by have := (st.primes r hr).1; omega) hcd
      have hpay := (hs.trans (predecessor_charge hf (hfloor r hr) hg)).trans
        (single_le_sum (f := slotCharge floor) (fun c _ => slot_nonneg hf c) hc)
      exact combine_tail z hz (fun s hs => hpure s (mem_of_mem_erase hs))
        (by linarith only [hpay, hbudget])
  · have he := not_nonempty_iff_eq_empty.mp hR
    subst R
    simp only [reciprocalSum, sum_empty, reserve]
    exact add_nonneg (add_nonneg (pure_nonneg hz) (mul_nonneg (by positivity) (three_nonneg hf)))
      (sum_nonneg (fun c _ => slot_nonneg hf c))

private theorem reciprocal_bound {R O : Finset ℕ} {floor b : ℕ} (st : State O R b)
    (hf : 2 ≤ floor) (hfloor : ∀ r ∈ R, floor ≤ r) :
    reciprocalSum R ≤ reserve floor (max 8192 (floor + 1)) b O :=
  sum_bound st hf (by omega) hfloor (fun r hr hu hb =>
    max_le (pure_large (st.primes r hr).1 (st.primes r hr).2 hu hb)
      (Nat.add_le_add_right (hfloor r hr) 1))

private theorem weight_ge_one (r : ℕ) : 1 ≤ weight r :=
  le_add_of_nonneg_right (by positivity)

private theorem mass_ge_one (R : Finset ℕ) : 1 ≤ mass R :=
  one_le_prod (fun r _ => weight_ge_one r)

private theorem mass_mul_bound (R : Finset ℕ) :
    mass R * (1 - reciprocalSum R) ≤ 1 := by
  induction R using Finset.induction_on with
  | empty => simp [mass, reciprocalSum]
  | insert r R hr ih =>
    have hmass : 0 ≤ mass R := (by norm_num : (0 : ℚ) ≤ 1).trans (mass_ge_one R)
    have hsum : 0 ≤ reciprocalSum R :=
      sum_nonneg (fun s _ => by positivity)
    have hn : 0 ≤ 1 / (r : ℚ) := by positivity
    have ha : (1 + 1 / (r : ℚ)) * (1 - (1 / (r : ℚ) + reciprocalSum R)) ≤
        1 - reciprocalSum R := by
      nlinarith only [mul_nonneg hn (add_nonneg hn hsum)]
    calc
      mass (insert r R) * (1 - reciprocalSum (insert r R)) =
          mass R * ((1 + 1 / (r : ℚ)) * (1 - (1 / (r : ℚ) + reciprocalSum R))) := by
            rw [mass, prod_insert hr, reciprocalSum, sum_insert hr]
            change weight r * mass R * (1 - (1 / (r : ℚ) + reciprocalSum R)) = _
            unfold weight
            ring
      _ ≤ mass R * (1 - reciprocalSum R) := mul_le_mul_of_nonneg_left ha hmass
      _ ≤ 1 := ih

private def trialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
    163, 167, 173]

private def passesTrial (r : ℕ) : Bool :=
  trialDivisors.all fun d => decide (d ≤ 1 ∨ r ≤ d ∨ r % d ≠ 0)

private theorem passes_of_prime {r : ℕ} (hp : r.Prime) : passesTrial r = true := by
  apply List.all_eq_true.mpr
  intro d _
  apply decide_eq_true
  by_contra! h
  rcases Nat.dvd_prime hp |>.mp (Nat.dvd_of_mod_eq_zero h.2.2) with h1 | h2 <;> omega

-- Enumerate shifts by doubling each permitted odd part, as in
-- `Core243Event.doubles_complete` in the merged proof of the preceding H1.
-- The upper endpoint bounds the shift r + 1.
private def shifts (floor top : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, d =>
    if d ≤ top then
      let tail := shifts floor top fuel (2 * d)
      if floor < d then (d - 1) :: tail else tail
    else []

private theorem shifts_complete (floor top fuel d k : ℕ) (hd : 0 < d)
    (hk : k < fuel) (hlo : floor < d * 2 ^ k) (hhi : d * 2 ^ k ≤ top) :
    d * 2 ^ k - 1 ∈ shifts floor top fuel d := by
  induction fuel generalizing d k with
  | zero => omega
  | succ fuel ih =>
    have hpow : 0 < (2 : ℕ) ^ k := by positivity
    have hbase := (Nat.le_mul_of_pos_right d hpow).trans hhi
    rw [shifts, if_pos hbase]
    cases k with
    | zero =>
      have h : floor < d := by simpa using hlo
      simp [h]
    | succ k =>
      have he : d * 2 ^ (k + 1) = (2 * d) * 2 ^ k := by rw [pow_succ]; ac_rfl
      rw [he] at hlo hhi ⊢
      have hh := ih (2 * d) k (by omega) (by omega) hlo hhi
      split
      · exact List.mem_cons_of_mem _ hh
      · exact hh

private structure Candidate where
  number : ℕ
  spent : List ℕ
  threes : ℕ

private def candidates (forbidden : List ℕ) (floor top b : ℕ) (O : List ℕ) : List Candidate :=
  (O.sublists.flatMap fun slots =>
    (List.range (b + 1)).flatMap fun j =>
      (shifts floor top (top.log2 + 1) (3 ^ j * slots.prod)).map fun r =>
        ⟨r, slots, j⟩).filter fun c => !forbidden.contains c.number && passesTrial c.number

private theorem candidates_complete {forbidden O : List ℕ} {R : Finset ℕ}
    {floor top b r : ℕ} (st : State O.toFinset R b) (hO : O.Nodup)
    (hr : r ∈ R) (least : ∀ s ∈ R, r ≤ s) (hlo : floor ≤ r) (hhi : r < top)
    (hforbidden : r ∉ forbidden) :
    ∃ c ∈ candidates forbidden floor top b O,
      c.number = r ∧ c.spent.toFinset = used r ∧ c.threes = cost r := by
  let slots := O.filter (fun c => decide (c ∈ used r))
  have hs : slots.toFinset = used r := by
    ext c
    simp only [slots, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hc => ⟨List.mem_toFinset.mp (st.least_used hr least hc), hc⟩⟩
  have hp : slots.prod = ∏ c ∈ used r, c := by
    have he : slots.toFinset.prod id = (slots.map id).prod :=
      List.prod_toFinset id (hO.filter (fun c => decide (c ∈ used r)))
    rw [hs] at he
    simpa only [List.map_id_fun, id_eq] using he.symm
  let d := 3 ^ cost r * slots.prod
  let k := (r + 1).factorization 2
  have he : r + 1 = d * 2 ^ k := by
    rw [shift_shape (st.square r hr), ← hp]
    dsimp [d, k]
    ac_rfl
  have hd : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega, zero_mul] at he
    omega
  have hk : k < top.log2 + 1 := by
    have hpow : (2 : ℕ) ^ k ≤ top :=
      (Nat.le_mul_of_pos_left _ hd).trans (by rw [← he]; omega)
    exact Nat.lt_succ_of_le ((Nat.le_log2 (by omega)).mpr hpow)
  have herm := shifts_complete floor top (top.log2 + 1) d k hd hk
    (by rw [← he]; omega) (by rw [← he]; omega)
  rw [← he, Nat.add_sub_cancel] at herm
  refine ⟨⟨r, slots, cost r⟩, ?_, rfl, hs, rfl⟩
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨slots, List.mem_sublists.mpr List.filter_sublist, ?_⟩
    apply List.mem_flatMap.mpr
    exact ⟨cost r, List.mem_range.mpr (Nat.lt_succ_of_le (st.cost_le hr)),
      List.mem_map.mpr ⟨r, herm, rfl⟩⟩
  · simpa [passes_of_prime (st.primes r hr).2] using hforbidden

private def remainingSlots (O : List ℕ) (c : Candidate) : List ℕ :=
  c.number :: O.filter (fun p => !c.spent.contains p)

private theorem remainingSlots_toFinset (O : List ℕ) (c : Candidate) :
    (remainingSlots O c).toFinset = insert c.number (O.toFinset \ c.spent.toFinset) := by
  rw [remainingSlots, List.toFinset_cons]
  congr 1
  ext p
  simp

private theorem remainingSlots_nodup {O : List ℕ} {c : Candidate} (hO : O.Nodup)
    (hc : c.number ∉ O.toFinset) : (remainingSlots O c).Nodup :=
  List.nodup_cons.mpr ⟨fun h => hc (List.mem_toFinset.mpr (List.mem_filter.mp h).1), hO.filter _⟩

private def upper : ℚ := (257 * 8631514233) / 2 ^ 41

-- This rational endpoint lies just below the lower endpoint in H2.
private def lower : ℚ := 10087656655 / 10000000000

private theorem lower_pos : 0 < lower := by norm_num [lower]

private theorem upper_pos : 0 < upper := by norm_num [upper]

private theorem cutoff_sound {R O : Finset ℕ} {b cut : ℕ} {w : ℚ} (st : State O R b)
    (hc : 2 ≤ cut) (hfloor : ∀ r ∈ R, cut ≤ r)
    (hcut : w < lower * (1 - reserve cut (max 8192 (cut + 1)) b O)) :
    w * mass R < lower := by
  have hb := reciprocal_bound st hc hfloor
  have hm : 0 < mass R := zero_lt_one.trans_le (mass_ge_one R)
  calc
    w * mass R < (lower * (1 - reserve cut (max 8192 (cut + 1)) b O)) * mass R :=
      mul_lt_mul_of_pos_right hcut hm
    _ = lower * (mass R * (1 - reserve cut (max 8192 (cut + 1)) b O)) := by ring
    _ ≤ lower * (mass R * (1 - reciprocalSum R)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) hm.le) lower_pos.le
    _ ≤ lower * 1 := mul_le_mul_of_nonneg_left (mass_mul_bound R) lower_pos.le
    _ = lower := mul_one _

private def listReserve (floor b : ℕ) (O : List ℕ) : ℚ :=
  pureCharge (max 8192 (floor + 1)) + (b : ℚ) * threeCharge floor +
    (O.map (slotCharge floor)).sum

private theorem listReserve_eq {O : List ℕ} (hO : O.Nodup) (floor b : ℕ) :
    listReserve floor b O = reserve floor (max 8192 (floor + 1)) b O.toFinset := by
  unfold listReserve reserve
  rw [List.sum_toFinset _ hO]

private def bisect (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if test mid then bisect test fuel lo mid else bisect test fuel (mid + 1) hi
    else hi

private def insufficient (O : List ℕ) (b : ℕ) (w : ℚ) (cut : ℕ) : Bool :=
  decide (w < lower * (1 - listReserve cut b O))

-- A branch closes when its prefix reaches the upper endpoint or when the
-- tail bound forces the next least prime into a finite interval whose branches all close.
private def certify (forbidden : List ℕ) : ℕ → ℕ → List ℕ → ℕ → ℚ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, floor, O, b, w =>
    if upper ≤ w then true
    else
      let cut := bisect (insufficient O b w) 15 floor 30000
      decide (floor ≤ cut) && insufficient O b w cut &&
        (candidates forbidden floor cut b O).all (fun c =>
          certify forbidden fuel (c.number + 1) (remainingSlots O c) (b - c.threes)
            (w * weight c.number))

private theorem certify_sound {forbidden O : List ℕ} {R : Finset ℕ}
    {fuel floor b : ℕ} {w : ℚ} (st : State O.toFinset R b) (hO : O.Nodup)
    (hf : 2 ≤ floor) (hfloor : ∀ r ∈ R, floor ≤ r) (hforbidden : ∀ r ∈ R, r ∉ forbidden)
    (hwlo : lower ≤ w * mass R) (hwhi : w * mass R < upper)
    (checked : certify forbidden fuel floor O b w = true) : False := by
  induction fuel generalizing O R floor b w with
  | zero => simp [certify] at checked
  | succ fuel ih =>
    rw [certify] at checked
    split at checked
    · rename_i h
      exact hwhi.not_ge (h.trans (le_mul_of_one_le_right (upper_pos.le.trans h) (mass_ge_one R)))
    · let cut := bisect (insufficient O b w) 15 floor 30000
      change ((decide (floor ≤ cut) && insufficient O b w cut) &&
        (candidates forbidden floor cut b O).all _) = true at checked
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, insufficient] at checked
      obtain ⟨⟨hcut, hsmall⟩, hcheck⟩ := checked
      rw [listReserve_eq hO] at hsmall
      have exists_lt : ∃ r ∈ R, r < cut := by
        by_contra! h
        exact (cutoff_sound st (hf.trans hcut) h hsmall).not_ge hwlo
      obtain ⟨s, hs, hsc⟩ := exists_lt
      have hn : R.Nonempty := ⟨s, hs⟩
      let r := R.min' hn
      have hr : r ∈ R := min'_mem R hn
      have least : ∀ s ∈ R, r ≤ s := fun s hs => min'_le R s hs
      obtain ⟨c, hc, hnumber, hspent, hthrees⟩ :=
        candidates_complete st hO hr least (hfloor r hr) ((least s hs).trans_lt hsc)
          (hforbidden r hr)
      have hnext : State (remainingSlots O c).toFinset (R.erase r) (b - c.threes) := by
        rw [remainingSlots_toFinset, hnumber, hspent, hthrees]
        exact st.erase hr
      have hnodup : (remainingSlots O c).Nodup := remainingSlots_nodup hO
        (fun h => disjoint_left.mp st.disjoint h (hnumber.symm ▸ hr))
      have hm : w * mass R = (w * weight c.number) * mass (R.erase r) := by
        rw [hnumber]
        unfold mass
        rw [← mul_prod_erase R weight hr, mul_assoc]
      rw [hm] at hwlo hwhi
      apply ih hnext hnodup (by have := (st.primes r hr).1; omega) _ _ hwlo hwhi (hcheck c hc)
      · intro t ht
        have hle := least t (mem_of_mem_erase ht)
        have hne := (mem_erase.mp ht).1
        omega
      · exact fun t ht => hforbidden t (mem_of_mem_erase ht)

private def baseSlots : List ℕ := [31, 47, 71, 73, 127]

private def excluded : List ℕ := [257, 331, 661]

private theorem initial_state (S : Finset ℕ)
    (hS : ∀ r ∈ S, 127 < r ∧ r.Prime)
    (hclosed : ∀ r ∈ S, ∀ c : ℕ, c.Prime → c ∣ r + 1 →
      c ∈ ({2, 3, 31, 47, 71, 73, 127} : Finset ℕ) ∨ c ∈ S)
    (hsquare : ∀ c ∈ S, ¬ c ^ 2 ∣ ∏ r ∈ S, (r + 1))
    (hspecial : ∀ c ∈ ({31, 47, 71, 73, 127} : Finset ℕ), ¬ c ^ 2 ∣ ∏ r ∈ S, (r + 1))
    (hbudget : (∑ r ∈ S, cost r) ≤ 2) :
    State baseSlots.toFinset S 2 := by
  have closed (r : ℕ) (hr : r ∈ S) : used r ⊆ baseSlots.toFinset ∪ S := by
    intro c hc
    obtain ⟨hp, h2, h3, hd⟩ := mem_used.mp hc
    rcases hclosed r hr c hp hd with h | h
    · exact mem_union_left _ (by simpa [baseSlots, h2, h3] using h)
    · exact mem_union_right _ h
  have no_square {r c : ℕ} (hr : r ∈ S) (hc : c ∈ used r) :
      ¬ c ^ 2 ∣ ∏ s ∈ S, (s + 1) := by
    rcases mem_union.mp (closed r hr hc) with ho | hS
    · exact hspecial c (by simpa [baseSlots] using ho)
    · exact hsquare c hS
  have disj : Disjoint baseSlots.toFinset S := by
    apply disjoint_left.mpr
    intro c hc hcs
    have ⟨h, _⟩ := hS c hcs
    simp [baseSlots] at hc
    omega
  refine ⟨hS, disj, closed, ?_, ?_, hbudget⟩
  · intro r hr s hs hne
    apply disjoint_left.mpr
    intro c hc ht
    have hd := (mem_used.mp hc).2.2.2
    have hds := (mem_used.mp ht).2.2.2
    have he := hds.trans (dvd_prod_of_mem (fun t => t + 1) (mem_erase.mpr ⟨hne.symm, hs⟩))
    have h := mul_dvd_mul hd he
    rw [← pow_two, mul_prod_erase S (fun t => t + 1) hr] at h
    exact no_square hr hc h
  · intro r hr c hc hd
    exact no_square hr hc (hd.trans (dvd_prod_of_mem (fun t => t + 1) hr))

private theorem mass_window {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime)
    (hlo : 257 * 8631514233 * (∏ r ∈ S, r) * 2 ^ 424 ≤
      2 ^ 41 * (∏ r ∈ S, (r + 1)) * (2 ^ 424 + 1))
    (hhi : 2 ^ 41 * (∏ r ∈ S, (r + 1)) < 257 * 8631514233 * (∏ r ∈ S, r)) :
    lower ≤ mass S ∧ mass S < upper := by
  let N := ∏ r ∈ S, ((r : ℚ) + 1)
  let D := ∏ r ∈ S, (r : ℚ)
  have hd : 0 < D := prod_pos (fun r hr => by exact_mod_cast (hS r hr).pos)
  have hm : mass S = N / D := by
    unfold mass N D
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro r hr
    have h : (0 : ℚ) < r := by exact_mod_cast (hS r hr).pos
    rw [weight, add_div, div_self h.ne']
  have h1 : (257 * 8631514233 : ℚ) * D * 2 ^ 424 ≤ 2 ^ 41 * N * (2 ^ 424 + 1) := by
    have h := (Nat.cast_le (α := ℚ)).mpr hlo
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat] using h
  have h2 : (2 : ℚ) ^ 41 * N < (257 * 8631514233 : ℚ) * D := by
    have h := (Nat.cast_lt (α := ℚ)).mpr hhi
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat] using h
  rw [hm]
  constructor
  · have hnum : lower ≤ upper * ((2 : ℚ) ^ 424 / (2 ^ 424 + 1)) := by decide +kernel
    apply hnum.trans
    apply (le_div_iff₀ hd).mpr
    unfold upper
    calc
      _ = ((257 * 8631514233 : ℚ) * D * 2 ^ 424) / (2 ^ 41 * (2 ^ 424 + 1)) := by
        rw [div_mul_div_comm, div_mul_eq_mul_div]
        congr 1
        ac_rfl
      _ ≤ N := (div_le_iff₀ (by positivity)).mpr (h1.trans_eq (by ac_rfl))
  · apply (div_lt_iff₀ hd).mpr
    unfold upper
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ (by positivity)).mpr ((mul_comm N _).trans_lt h2)

private theorem small_census :
    ((candidates excluded 128 284 2 baseSlots).all fun c => [191, 281, 283].contains c.number) = true := by
  decide +kernel

private inductive Supplier
  | p761 | p1523 | p7873 | p18541

private def Supplier.candidate : Supplier → Candidate
  | .p761 => ⟨761, [127], 1⟩
  | .p1523 => ⟨1523, [127], 1⟩
  | .p7873 => ⟨7873, [31, 127], 0⟩
  | .p18541 => ⟨18541, [73, 127], 0⟩

private abbrev Supplier.number (q : Supplier) : ℕ := q.candidate.number

private theorem supplier_of_mem {q : ℕ} (hq : q ∈ ({761, 1523, 7873, 18541} : Finset ℕ)) :
    ∃ c : Supplier, c.number = q := by
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨.p761, rfl⟩
  · exact ⟨.p1523, rfl⟩
  · exact ⟨.p7873, rfl⟩
  · exact ⟨.p18541, rfl⟩

set_option maxRecDepth 10000 in
private theorem supplier_shape (q : Supplier) :
    used q.number = q.candidate.spent.toFinset ∧ cost q.number = q.candidate.threes := by
  cases q <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem supplier_certified (q : Supplier) :
    certify (q.number :: excluded) 16 284 (remainingSlots baseSlots q.candidate)
      (2 - q.candidate.threes) (weight q.number) = true := by
  cases q <;> decide +kernel

end OMA.Erdos1052SmallSupplier

open OMA.Erdos1052SmallSupplier in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro S hS hclosed hsquare hspecial hthree hsupplier hlower hupper
  obtain ⟨q, hq, _, hqmem⟩ := hsupplier
  obtain ⟨Q, rfl⟩ := supplier_of_mem hqmem
  have st := initial_state S (fun r hr => ⟨(hS r hr).1, (hS r hr).2.1⟩) hclosed hsquare
    (fun c hc => (hspecial c hc).2) hthree.le
  have hnot (r : ℕ) (hr : r ∈ S) : r ∉ excluded := by
    simpa [excluded] using (hS r hr).2.2
  have hn : S.Nonempty := ⟨Q.number, hq⟩
  let m := S.min' hn
  have hm : m ∈ S := Finset.min'_mem S hn
  have least : ∀ r ∈ S, m ≤ r := fun r hr => Finset.min'_le S r hr
  have hnbase : baseSlots.Nodup := by decide
  by_cases hsmall : m < 284
  · obtain ⟨c, hc, he, _, _⟩ := candidates_complete st hnbase hm least
      (hS m hm).1 hsmall (hnot m hm)
    have hmem := List.all_eq_true.mp small_census c hc
    rw [he] at hmem
    exact ⟨m, hm, by simpa using List.contains_iff_mem.mp hmem, least⟩
  · exfalso
    obtain ⟨hqf, hqc⟩ := supplier_shape Q
    have next : State (remainingSlots baseSlots Q.candidate).toFinset (S.erase Q.number)
        (2 - Q.candidate.threes) := by
      rw [remainingSlots_toFinset, ← hqf, ← hqc]
      exact st.erase hq
    have hnd : (remainingSlots baseSlots Q.candidate).Nodup :=
      remainingSlots_nodup hnbase (fun h => Finset.disjoint_left.mp st.disjoint h hq)
    have hf : ∀ r ∈ S.erase Q.number, 284 ≤ r := fun r hr =>
      (Nat.le_of_not_gt hsmall).trans (least r (Finset.mem_of_mem_erase hr))
    have hforb : ∀ r ∈ S.erase Q.number, r ∉ Q.number :: excluded := by
      intro r hr
      have ⟨hne, hrS⟩ := Finset.mem_erase.mp hr
      simpa [hne] using hnot r hrS
    have hw := mass_window (fun r hr => (hS r hr).2.1) hlower hupper
    have he : weight Q.number * mass (S.erase Q.number) = mass S :=
      Finset.mul_prod_erase S weight hq
    rw [← he] at hw
    exact certify_sound next hnd (by decide) hf hforb hw.1 hw.2 (supplier_certified Q)
