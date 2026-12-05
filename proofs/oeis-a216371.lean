import OMAStatements.S_oeis_a216371
import Mathlib

open OMA.S_oeis_a216371

theorem OMA.oddPart_two_pow_mul (k x : ℕ) (hx : Odd x) : oddPart (2 ^ k * x) = x := by
  unfold oddPart
  have h1 := Nat.ordCompl_self_pow_mul x k Nat.prime_two
  have h0 : x.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hx))
  have h2 : x / 2 ^ (x.factorization 2) = x := by rw [h0]; simp
  rw [h1, h2]

theorem OMA.step_spec (b x : ℕ) (hb : Odd b) (hx : Odd x) (hxb : x < b) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k * step b x = b - x ∧ Odd (step b x) := by
  have hy : b - x ≠ 0 := by omega
  have h2 : 2 ∣ b - x := by
    obtain ⟨c, hc⟩ := hb
    obtain ⟨d, hd⟩ := hx
    omega
  refine ⟨(b - x).factorization 2, ?_, ?_, ?_⟩
  · exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hy h2
  · exact Nat.ordProj_mul_ordCompl_eq_self (b - x) 2
  · have h3 := Nat.not_dvd_ordCompl Nat.prime_two hy
    rw [Nat.two_dvd_ne_zero] at h3
    exact Nat.odd_iff.mpr h3

theorem OMA.step_mem (b x : ℕ) (hb : Odd b) (hx : Odd x) (hxb : x < b) :
    Odd (step b x) ∧ 2 * step b x < b := by
  obtain ⟨k, hk, he, ho⟩ := OMA.step_spec b x hb hx hxb
  refine ⟨ho, ?_⟩
  have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 * step b x ≤ 2 ^ k * step b x := Nat.mul_le_mul_right _ (by simpa using h1)
  have hx0 : 0 < x := hx.pos
  omega

theorem OMA.pred (b x : ℕ) (hb : Odd b) (hx : Odd x) (hx2 : 2 * x < b) :
    ∃ k y : ℕ, 1 ≤ k ∧ Odd y ∧ 2 * y < b ∧ y + 2 ^ k * x = b ∧ step b y = x := by
  have hx0 : 0 < x := hx.pos
  have hex : ∃ j : ℕ, b ≤ 2 ^ j * x := ⟨b, by
    calc b ≤ 2 ^ b := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ b * x := Nat.le_mul_of_pos_right _ hx0⟩
  have hj := Nat.find_spec hex
  have hmin : ∀ i, i < Nat.find hex → ¬ b ≤ 2 ^ i * x := fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = j at hj hmin
  rcases j with _ | _ | k
  · simp only [pow_zero, one_mul] at hj; omega
  · simp only [zero_add, pow_one] at hj; omega
  · have h1 : ¬ b ≤ 2 ^ (k + 1) * x := hmin (k + 1) (by omega)
    have h2 : 2 ^ (k + 1 + 1) * x = 2 * (2 ^ (k + 1) * x) := by ring
    have h3 : 2 ^ (k + 1) * x = 2 * (2 ^ k * x) := by ring
    rw [h2] at hj
    obtain ⟨c, hc⟩ := hb
    refine ⟨k + 1, b - 2 ^ (k + 1) * x, by omega, ?_, by omega, by omega, ?_⟩
    · rw [Nat.odd_iff]; omega
    · have h4 : b - (b - 2 ^ (k + 1) * x) = 2 ^ (k + 1) * x := by omega
      unfold step
      rw [h4]
      exact OMA.oddPart_two_pow_mul _ _ hx

theorem OMA.orbit_of_pow (b : ℕ) (hb : Odd b) (hb3 : 3 ≤ b) :
    ∀ s x : ℕ, Odd x → 2 * x < b →
      ((x : ZMod b) * 2 ^ s = 1 ∨ (x : ZMod b) * 2 ^ s = -1) → ∃ i : ℕ, (step b)^[i] 1 = x := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro x hx hx2 hs
    by_cases hx1 : x = 1
    · exact ⟨0, by simp [hx1]⟩
    obtain ⟨k, y, hk, hy, hy2, hyx, hstep⟩ := OMA.pred b x hb hx hx2
    have hy0 : 0 < y := hy.pos
    have hks : k ≤ s := by
      by_contra hlt
      rw [Nat.not_le] at hlt
      have h1 : 2 * (x * 2 ^ s) ≤ 2 ^ k * x := by
        have h0 : 2 ^ (s + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlt
        calc 2 * (x * 2 ^ s) = 2 ^ (s + 1) * x := by ring
          _ ≤ 2 ^ k * x := Nat.mul_le_mul_right _ h0
      have hlt' : x * 2 ^ s + 1 < b := by omega
      rcases hs with hs | hs
      · have h2 : ((x * 2 ^ s : ℕ) : ZMod b) = ((1 : ℕ) : ZMod b) := by push_cast; exact hs
        rw [ZMod.natCast_eq_natCast_iff] at h2
        have h3 : x * 2 ^ s = 1 := Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)
        exact hx1 (Nat.eq_one_of_mul_eq_one_right h3)
      · have h2 : ((x * 2 ^ s + 1 : ℕ) : ZMod b) = 0 := by push_cast; rw [hs]; ring
        rw [ZMod.natCast_eq_zero_iff] at h2
        have h3 := Nat.le_of_dvd (by omega) h2
        omega
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hks
    have hyz : (y : ZMod b) = -(2 ^ k * (x : ZMod b)) := by
      have h5 : ((y + 2 ^ k * x : ℕ) : ZMod b) = 0 := by rw [hyx]; exact ZMod.natCast_self b
      push_cast at h5
      linear_combination h5
    have hys : (y : ZMod b) * 2 ^ s' = 1 ∨ (y : ZMod b) * 2 ^ s' = -1 := by
      rcases hs with hs | hs
      · right; rw [hyz]; linear_combination (-1 : ZMod b) * hs
      · left; rw [hyz]; linear_combination (-1 : ZMod b) * hs
    obtain ⟨i, hi⟩ := ih s' (by omega) y hy hy2 hys
    exact ⟨i + 1, by rw [Function.iterate_succ_apply', hi, hstep]⟩

theorem OMA.orbit_mem (b : ℕ) (hb : Odd b) (hb3 : 3 ≤ b) :
    ∀ i : ℕ, Odd ((step b)^[i] 1) ∧ 2 * (step b)^[i] 1 < b ∧
      ∃ s : ℕ, (((step b)^[i] 1 : ℕ) : ZMod b) * 2 ^ s = 1 ∨
        (((step b)^[i] 1 : ℕ) : ZMod b) * 2 ^ s = -1 := by
  intro i
  induction i with
  | zero => exact ⟨by simp, by simpa using (by omega : 2 < b), 0, by simp⟩
  | succ i ih =>
    obtain ⟨ho, hlt, s, hs⟩ := ih
    rw [Function.iterate_succ_apply']
    generalize (step b)^[i] 1 = x at ho hlt hs
    obtain ⟨k, hk, he, ho'⟩ := OMA.step_spec b x hb ho (by omega)
    have hm := OMA.step_mem b x hb ho (by omega)
    refine ⟨hm.1, hm.2, k + s, ?_⟩
    have hz : (2 : ZMod b) ^ k * (step b x : ZMod b) + (x : ZMod b) = 0 := by
      have h5 : ((2 ^ k * step b x + x : ℕ) : ZMod b) = 0 := by
        rw [he, Nat.sub_add_cancel (by omega)]; exact ZMod.natCast_self b
      push_cast at h5
      exact h5
    rcases hs with hs | hs
    · right
      linear_combination (2 : ZMod b) ^ s * hz - hs
    · left
      linear_combination (2 : ZMod b) ^ s * hz - hs

def OMA.QQ (b : ℕ) : Prop := ∀ x : ℕ, Odd x → 2 * x < b →
  ∃ s : ℕ, (x : ZMod b) * 2 ^ s = 1 ∨ (x : ZMod b) * 2 ^ s = -1

theorem OMA.mem_L (b x : ℕ) (hb : Odd b) :
    x ∈ (List.range ((b + 1) / 4)).map (fun i => 2 * i + 1) ↔ Odd x ∧ 2 * x < b := by
  simp only [List.mem_map, List.mem_range]
  obtain ⟨c, hc⟩ := hb
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, by omega⟩
  · rintro ⟨⟨d, hd⟩, h2⟩
    exact ⟨d, by omega, by omega⟩

theorem OMA.rhs_iff (b : ℕ) (hb : Odd b) (hb3 : 3 ≤ b) :
    (topRow b).Perm ((List.range ((b + 1) / 4)).map (fun i => 2 * i + 1)) ↔ OMA.QQ b := by
  constructor
  · intro hperm x hx hx2
    have hxL : x ∈ (List.range ((b + 1) / 4)).map (fun i => 2 * i + 1) :=
      (OMA.mem_L b x hb).2 ⟨hx, hx2⟩
    have hxT : x ∈ topRow b := hperm.mem_iff.2 hxL
    unfold topRow at hxT
    simp only [List.mem_map, List.mem_range] at hxT
    obtain ⟨i, -, rfl⟩ := hxT
    exact (OMA.orbit_mem b hb hb3 i).2.2
  · intro hQ
    have hper : 0 < Function.minimalPeriod (step b) 1 := by
      obtain ⟨k, y, hk, hy, hy2, hyx, hstep⟩ := OMA.pred b 1 hb (by simp) (by omega)
      obtain ⟨s, hs⟩ := hQ y hy hy2
      obtain ⟨i, hi⟩ := OMA.orbit_of_pow b hb hb3 s y hy hy2 hs
      refine Function.IsPeriodicPt.minimalPeriod_pos (Nat.succ_pos i) ?_
      show (step b)^[i + 1] 1 = 1
      rw [Function.iterate_succ_apply', hi, hstep]
    refine (List.perm_ext_iff_of_nodup ?_ ?_).2 ?_
    · unfold topRow
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj hij
      exact Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.1 hi) (List.mem_range.1 hj) hij
    · refine List.Nodup.map ?_ List.nodup_range
      intro i j hij
      simp only at hij
      omega
    · intro x
      rw [OMA.mem_L b x hb]
      unfold topRow
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, -, rfl⟩
        exact ⟨(OMA.orbit_mem b hb hb3 i).1, (OMA.orbit_mem b hb hb3 i).2.1⟩
      · rintro ⟨hx, hx2⟩
        obtain ⟨s, hs⟩ := hQ x hx hx2
        obtain ⟨i, hi⟩ := OMA.orbit_of_pow b hb hb3 s x hx hx2 hs
        exact ⟨i % Function.minimalPeriod (step b) 1, Nat.mod_lt _ hper, by
          rw [Function.iterate_mod_minimalPeriod_eq, hi]⟩

theorem OMA.prime_of_QQ (b : ℕ) (hb : Odd b) (hb3 : 3 ≤ b) (hQ : OMA.QQ b) : b.Prime := by
  by_contra hnp
  have hpp : (b.minFac).Prime := Nat.minFac_prime (by omega)
  have hpd : b.minFac ∣ b := Nat.minFac_dvd b
  have hsq : b.minFac ^ 2 ≤ b := Nat.minFac_sq_le_self (by omega) hnp
  generalize b.minFac = p at hpp hpd hsq
  have hpodd : Odd p := by
    rcases hpp.eq_two_or_odd' with h2 | h2
    · exfalso
      rw [h2] at hpd
      obtain ⟨c, hc⟩ := hb
      omega
    · exact h2
  have hp3 : 3 ≤ p := by
    have h2 := hpp.two_le
    obtain ⟨c, hc⟩ := hpodd
    omega
  have h2p : 2 * p < b := by
    rw [sq] at hsq
    nlinarith [Nat.mul_le_mul_right p hp3]
  obtain ⟨s, hs⟩ := hQ p hpodd h2p
  have : Fact (1 < p) := ⟨by omega⟩
  have h0 : (ZMod.castHom hpd (ZMod p)) (p : ZMod b) = 0 := by
    rw [map_natCast]; exact ZMod.natCast_self p
  rcases hs with hs | hs
  · have h1 := congrArg (ZMod.castHom hpd (ZMod p)) hs
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  · have h1 := congrArg (ZMod.castHom hpd (ZMod p)) hs
    rw [map_mul, h0, zero_mul, map_neg, map_one] at h1
    have h2 : (1 : ZMod p) = 0 := neg_eq_zero.mp h1.symm
    exact one_ne_zero h2

def OMA.RR (b : ℕ) : Prop :=
  ∀ r : ZMod b, r ≠ 0 → ∃ s : ℕ, r * 2 ^ s = 1 ∨ r * 2 ^ s = -1

theorem OMA.two_ne_zero' (p : ℕ) [Fact p.Prime] (hodd : Odd p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h2 := Nat.le_of_dvd (by norm_num) h1
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨c, hc⟩ := hodd
  omega

theorem OMA.RR_of_QQ (p : ℕ) [Fact p.Prime] (hodd : Odd p) (hQ : OMA.QQ p) : OMA.RR p := by
  have hp2 := (Fact.out : p.Prime).two_le
  have h2 : (2 : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (OMA.two_ne_zero' p hodd)
  have hpow : (2 : ZMod p) * 2 ^ (p - 2) = 1 := by
    rw [← pow_succ']
    have h3 : p - 2 + 1 = p - 1 := by obtain ⟨c, hc⟩ := hodd; omega
    rw [h3]; exact h2
  have main : ∀ a : ℕ, 0 < a → a < p →
      ∃ s : ℕ, (a : ZMod p) * 2 ^ s = 1 ∨ (a : ZMod p) * 2 ^ s = -1 := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha0 hap
      rcases Nat.even_or_odd a with he | ho
      · obtain ⟨a', ha'⟩ := he
        obtain ⟨s, hs⟩ := ih a' (by omega) (by omega) (by omega)
        refine ⟨s + (p - 2), ?_⟩
        have hcast : (a : ZMod p) = 2 * (a' : ZMod p) := by rw [ha']; push_cast; ring
        rcases hs with hs | hs
        · left; rw [hcast, pow_add]
          linear_combination (2 * 2 ^ (p - 2) : ZMod p) * hs + hpow
        · right; rw [hcast, pow_add]
          linear_combination (2 * 2 ^ (p - 2) : ZMod p) * hs - hpow
      · by_cases h : 2 * a < p
        · exact hQ a ho h
        · have hlt : p - a < a := by obtain ⟨c, hc⟩ := hodd; omega
          obtain ⟨s, hs⟩ := ih (p - a) hlt (by omega) (by omega)
          refine ⟨s, ?_⟩
          have hcast : ((p - a : ℕ) : ZMod p) = -(a : ZMod p) := by
            rw [Nat.cast_sub hap.le, ZMod.natCast_self, zero_sub]
          rw [hcast] at hs
          rcases hs with hs | hs
          · right; linear_combination (-1 : ZMod p) * hs
          · left; linear_combination (-1 : ZMod p) * hs
  intro r hr
  have hv : ((r.val : ℕ) : ZMod p) = r := ZMod.natCast_zmod_val r
  have h5 := main r.val (by
      rcases Nat.eq_zero_or_pos r.val with h | h
      · exact absurd ((ZMod.val_eq_zero r).1 h) hr
      · exact h) (ZMod.val_lt r)
  rwa [hv] at h5

theorem OMA.QQ_of_RR (p : ℕ) (hR : OMA.RR p) : OMA.QQ p := by
  intro x hx hx2
  apply hR
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have h1 := Nat.le_of_dvd hx.pos h
  omega

def OMA.MM (p m : ℕ) : Prop := (2 : ZMod p) ^ m = 1 ∨ (2 : ZMod p) ^ m = -1

theorem OMA.A003558_eq (p : ℕ) (hodd : Odd p) :
    A003558 ((p - 1) / 2) = sInf {m : ℕ | 0 < m ∧ OMA.MM p m} := by
  have hp : 2 * ((p - 1) / 2) + 1 = p := by obtain ⟨c, hc⟩ := hodd; omega
  unfold A003558
  rw [hp]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, OMA.MM]
  have e1 : (2 ^ m ≡ 1 [MOD p]) ↔ (2 : ZMod p) ^ m = 1 := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  have e2 : (p ∣ 2 ^ m + 1) ↔ (2 : ZMod p) ^ m = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact eq_neg_iff_add_eq_zero.symm
  rw [e1, e2]

theorem OMA.pm_mul {p : ℕ} (a b : ZMod p) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

theorem OMA.pm_pow {p : ℕ} (a : ZMod p) (ha : a = 1 ∨ a = -1) (n : ℕ) :
    a ^ n = 1 ∨ a ^ n = -1 := by
  induction n with
  | zero => left; simp
  | succ n ih => rw [pow_succ]; exact OMA.pm_mul _ _ ih ha

theorem OMA.qo_facts (p : ℕ) [Fact p.Prime] (hodd : Odd p) :
    ∃ q : ℕ, A003558 ((p - 1) / 2) = q ∧ 0 < q ∧ OMA.MM p q ∧
      (∀ m, OMA.MM p m → q ∣ m) ∧ q ∣ p / 2 := by
  have hp2 := (Fact.out : p.Prime).two_le
  have h20 := OMA.two_ne_zero' p hodd
  have hhalf : OMA.MM p (p / 2) := ZMod.pow_div_two_eq_neg_one_or_one p h20
  have hne : {m : ℕ | 0 < m ∧ OMA.MM p m}.Nonempty :=
    ⟨p / 2, by obtain ⟨c, hc⟩ := hodd; omega, hhalf⟩
  have hmem := Nat.sInf_mem hne
  have hmin : ∀ m, 0 < m → OMA.MM p m → sInf {m : ℕ | 0 < m ∧ OMA.MM p m} ≤ m :=
    fun m h1 h2 => Nat.sInf_le ⟨h1, h2⟩
  rw [← OMA.A003558_eq p hodd] at hmem hmin
  generalize A003558 ((p - 1) / 2) = q at hmem hmin
  obtain ⟨hq0, hMq⟩ := hmem
  have hdiv : ∀ m, OMA.MM p m → q ∣ m := by
    intro m hm
    have hmod : OMA.MM p (m % q) := by
      have hdecomp : (2 : ZMod p) ^ m = 2 ^ (m % q) * (2 ^ q) ^ (m / q) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      have hpm := OMA.pm_pow _ hMq (m / q)
      unfold OMA.MM at hm ⊢
      rw [hdecomp] at hm
      rcases hpm with h | h
      · rw [h, mul_one] at hm; exact hm
      · rw [h] at hm
        rcases hm with hm | hm
        · right; linear_combination (-1 : ZMod p) * hm
        · left; linear_combination (-1 : ZMod p) * hm
    by_contra hnd
    have hpos : 0 < m % q := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    have h1 := hmin (m % q) hpos hmod
    have h2 := Nat.mod_lt m hq0
    omega
  exact ⟨q, rfl, hq0, hMq, hdiv, hdiv _ hhalf⟩

def OMA.FF (p : ℕ) : ℕ × ZMod p → ZMod p := fun x => x.2 * 2 ^ x.1

def OMA.DD (p q : ℕ) : Finset (ℕ × ZMod p) :=
  (Finset.range q) ×ˢ ({1, -1} : Finset (ZMod p))

theorem OMA.mem_DD (p q : ℕ) (s : ℕ) (e : ZMod p) :
    (s, e) ∈ OMA.DD p q ↔ s < q ∧ (e = 1 ∨ e = -1) := by
  unfold OMA.DD
  simp only [Finset.mem_product, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]

theorem OMA.card_univ_erase (p : ℕ) [Fact p.Prime] :
    (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

theorem OMA.card_le_of_RR (p q : ℕ) [Fact p.Prime] (hq0 : 0 < q) (hMq : OMA.MM p q)
    (hR : OMA.RR p) : p - 1 ≤ 2 * q := by
  have hsub : (Finset.univ.erase (0 : ZMod p)) ⊆ (OMA.DD p q).image (OMA.FF p) := by
    intro r hr
    have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
    obtain ⟨s, hs⟩ := hR r⁻¹ (inv_ne_zero hr0)
    have hη := OMA.pm_pow _ hMq (s / q)
    have hdecomp : (2 : ZMod p) ^ s = 2 ^ (s % q) * (2 ^ q) ^ (s / q) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have hε := OMA.pm_mul _ _ hs hη
    have h2s : (r⁻¹ * 2 ^ s) * 2 ^ s = r := by
      rcases hs with hs | hs
      · rw [hs, one_mul]; exact ((inv_mul_eq_one₀ hr0).1 hs).symm
      · rw [hs]
        have h7 := (inv_mul_eq_iff_eq_mul₀ hr0).1 hs
        rw [h7]; ring
    rw [Finset.mem_image]
    refine ⟨(s % q, r⁻¹ * 2 ^ s * (2 ^ q) ^ (s / q)), ?_, ?_⟩
    · rw [OMA.mem_DD]
      exact ⟨Nat.mod_lt _ hq0, hε⟩
    · show r⁻¹ * 2 ^ s * (2 ^ q) ^ (s / q) * 2 ^ (s % q) = r
      linear_combination h2s - (r⁻¹ * 2 ^ s) * hdecomp
  have h1 := Finset.card_le_card hsub
  rw [OMA.card_univ_erase] at h1
  have h2 : ((OMA.DD p q).image (OMA.FF p)).card ≤ (OMA.DD p q).card := Finset.card_image_le
  have h3 : (OMA.DD p q).card ≤ q * 2 := by
    unfold OMA.DD
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_left q Finset.card_le_two
  omega

theorem OMA.RR_of_card (p q : ℕ) [Fact p.Prime] (hodd : Odd p) (_hq0 : 0 < q)
    (hMq : OMA.MM p q) (hdiv : ∀ m, OMA.MM p m → q ∣ m) (hcard : 2 * q = p - 1) : OMA.RR p := by
  have h20 := OMA.two_ne_zero' p hodd
  have h1n : (1 : ZMod p) ≠ -1 := by
    intro h
    apply h20
    linear_combination h
  have key : ∀ s t : ℕ, s ≤ t → t < q → ∀ e e' : ZMod p, (e = 1 ∨ e = -1) → (e' = 1 ∨ e' = -1) →
      e * 2 ^ s = e' * 2 ^ t → s = t := by
    intro s t hst htq e e' he he' h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    have h2s : (2 : ZMod p) ^ s ≠ 0 := pow_ne_zero _ h20
    have h' : e = e' * 2 ^ d := by
      apply mul_right_cancel₀ h2s
      rw [h, pow_add]; ring
    have hM : OMA.MM p d := by
      have he'2 : e' * e' = 1 := by rcases he' with rfl | rfl <;> simp
      have h8 : (2 : ZMod p) ^ d = e' * e := by
        rw [h']; linear_combination (-(2 : ZMod p) ^ d) * he'2
      unfold OMA.MM; rw [h8]; exact OMA.pm_mul _ _ he' he
    have h9 := hdiv d hM
    have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt h9 (by omega)
    omega
  have hinj : Set.InjOn (OMA.FF p) (OMA.DD p q : Set (ℕ × ZMod p)) := by
    rintro ⟨s, e⟩ hx ⟨t, e'⟩ hy hxy
    rw [Finset.mem_coe, OMA.mem_DD] at hx hy
    have hxy' : e * 2 ^ s = e' * 2 ^ t := hxy
    have hst : s = t := by
      rcases le_total s t with h | h
      · exact key s t h hy.1 e e' hx.2 hy.2 hxy'
      · exact (key t s h hx.1 e' e hy.2 hx.2 hxy'.symm).symm
    subst hst
    have hee : e = e' := mul_right_cancel₀ (pow_ne_zero _ h20) hxy'
    rw [hee]
  have hsub : (OMA.DD p q).image (OMA.FF p) ⊆ Finset.univ.erase (0 : ZMod p) := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨⟨s, e⟩, hx, rfl⟩ := hr
    rw [OMA.mem_DD] at hx
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
    show e * 2 ^ s ≠ 0
    refine mul_ne_zero ?_ (pow_ne_zero _ h20)
    rcases hx.2 with rfl | rfl <;> simp
  have hcardD : ((OMA.DD p q).image (OMA.FF p)).card = 2 * q := by
    rw [Finset.card_image_of_injOn hinj]
    unfold OMA.DD
    rw [Finset.card_product, Finset.card_range, Finset.card_pair h1n]; ring
  have heq : (OMA.DD p q).image (OMA.FF p) = Finset.univ.erase (0 : ZMod p) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardD, OMA.card_univ_erase, hcard])
  intro r hr
  have hmem : r ∈ (OMA.DD p q).image (OMA.FF p) := by
    rw [heq]; exact Finset.mem_erase.2 ⟨hr, Finset.mem_univ _⟩
  rw [Finset.mem_image] at hmem
  obtain ⟨⟨s, e⟩, hx, rfl⟩ := hmem
  rw [OMA.mem_DD] at hx
  refine ⟨q - s, ?_⟩
  have h10 : e * 2 ^ s * 2 ^ (q - s) = e * (2 : ZMod p) ^ q := by
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  show e * 2 ^ s * 2 ^ (q - s) = 1 ∨ e * 2 ^ s * 2 ^ (q - s) = -1
  rw [h10]
  exact OMA.pm_mul _ _ hx.2 hMq

theorem OMA.lhs_iff (p : ℕ) [Fact p.Prime] (hodd : Odd p) :
    A135303 ((p - 1) / 2) = 1 ↔ OMA.RR p := by
  obtain ⟨q, hq, hq0, hMq, hdiv, hdvd⟩ := OMA.qo_facts p hodd
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  have hp' : 2 * ((p - 1) / 2) + 1 = p := by obtain ⟨c, hc⟩ := hodd; omega
  have hle : 2 * q ≤ p - 1 := by
    have h1 := Nat.le_of_dvd (by obtain ⟨c, hc⟩ := hodd; omega) hdvd
    omega
  unfold A135303
  rw [hq, hp', Nat.totient_prime hp]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := hdvd
    have hlt : p - 1 < 2 * (2 * q) := by
      have h1 : (p - 1) / (2 * q) < 2 := by omega
      rw [Nat.div_lt_iff_lt_mul (by omega)] at h1
      exact h1
    have hpc : p - 1 = 2 * (q * c) := by obtain ⟨d, hd⟩ := hodd; omega
    have hc2 : c < 2 := by
      by_contra hge
      rw [Nat.not_lt] at hge
      have h2 : q * 2 ≤ q * c := Nat.mul_le_mul_left q hge
      omega
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [Nat.mul_zero] at hc
      omega
    have hc1 : c = 1 := by omega
    subst hc1
    exact OMA.RR_of_card p q hodd hq0 hMq hdiv (by omega)
  · intro hR
    have hge := OMA.card_le_of_RR p q hq0 hMq hR
    have h1 : p - 1 = 2 * q := by omega
    rw [h1]
    exact Nat.div_self (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a216371.main := by
  intro b hb hb3
  rw [OMA.rhs_iff b hb hb3]
  constructor
  · rintro ⟨hp, -, h⟩
    have : Fact b.Prime := ⟨hp⟩
    exact OMA.QQ_of_RR b ((OMA.lhs_iff b hb).1 h)
  · intro hQ
    have hp := OMA.prime_of_QQ b hb hb3 hQ
    have : Fact b.Prime := ⟨hp⟩
    exact ⟨hp, hb, (OMA.lhs_iff b hb).2 (OMA.RR_of_QQ b hb hQ)⟩
