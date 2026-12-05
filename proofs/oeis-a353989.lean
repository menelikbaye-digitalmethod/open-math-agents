import OMAStatements.S_oeis_a353989

/-!
The first occurrence of a new prime in an odd tail uses the argument in
Lagarias, Rains and Sloane, The EKG Sequence, Section 2
(https://arxiv.org/abs/math/0204011). Here a recurring prime and bit together
play the role of a recurring prime in the ordinary EKG sequence.
-/

namespace Proof_S_oeis_a353989

open OMA.S_oeis_a353989

private lemma common_bit {x y : ℕ} :
    x &&& y ≠ 0 ↔ ∃ b, x.testBit b = true ∧ y.testBit b = true := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero h
    exact ⟨b, (Bool.and_eq_true _ _).mp (by simpa only [Nat.testBit_land] using hb)⟩
  · rintro ⟨b, hx, hy⟩ h
    have hb : (x &&& y).testBit b = true := by simp [hx, hy]
    simp [h] at hb

private lemma gcd_gt_one {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hpos : 0 < x) : 1 < x.gcd y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hx hy))

private lemma shared_prime {x y : ℕ} (h : 1 < x.gcd y) :
    ∃ p, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  exact ⟨p, hp, hpd.trans (Nat.gcd_dvd_left _ _), hpd.trans (Nat.gcd_dvd_right _ _)⟩

private lemma bit_zero_odd {x : ℕ} : x.testBit 0 = true ↔ Odd x :=
  Nat.mod_two_eq_one_iff_testBit_zero.symm.trans Nat.odd_iff.symm

private lemma bit_zero_even {x : ℕ} : x.testBit 0 = false ↔ 2 ∣ x :=
  Nat.mod_two_eq_zero_iff_testBit_zero.symm.trans Nat.dvd_iff_mod_eq_zero.symm

private lemma bit_ne_zero_of_even {x b : ℕ} (hx : 2 ∣ x) (hb : x.testBit b = true) :
    0 < b := by
  by_contra! h
  have he : b = 0 := by omega
  rw [he, bit_zero_even.mpr hx] at hb
  contradiction

-- An odd modulus allows any prescribed low bits. The residue used here has exactly
-- the two requested bits, so it also gives even witnesses when both bits are positive.
private lemma large_bits {d : ℕ} (hd : Odd d) (b c B : ℕ) :
    ∃ x > B, d ∣ x ∧ x.testBit b = true ∧ x.testBit c = true ∧
      (0 < b → 0 < c → 2 ∣ x) := by
  let L := max b c + 1
  let r := (2 ^ b : ℕ) ||| (2 ^ c : ℕ)
  let z := Nat.chineseRemainder ((Nat.coprime_two_right.mpr hd).pow_right L) 0 r
  let t := d * 2 ^ L * (B + 1)
  have htd : d ∣ t := by
    dsimp [t]
    exact dvd_mul_of_dvd_left (dvd_mul_right d _) _
  have htL : 2 ^ L ∣ t := by
    dsimp [t]
    exact dvd_mul_of_dvd_left (dvd_mul_left (2 ^ L) d) _
  have hdd : 0 < d := by
    obtain ⟨k, hk⟩ := hd
    omega
  have ht : B < t := by
    have hmult : 0 < d * 2 ^ L := Nat.mul_pos hdd (pow_pos (by decide) _)
    have hle : B + 1 ≤ t := Nat.le_mul_of_pos_left _ hmult
    omega
  have hz : d ∣ z.val := Nat.modEq_zero_iff_dvd.mp z.property.1
  have hmod : Nat.ModEq (2 ^ L) (z.val + t) r := by
    simpa only [add_zero] using z.property.2.add (Nat.modEq_zero_iff_dvd.mpr htL)
  have hbit (i : ℕ) (hi : i < L) : (z.val + t).testBit i = r.testBit i := by
    have he := congrArg (fun x : ℕ => x.testBit i) hmod
    simpa only [Nat.testBit_mod_two_pow, decide_eq_true_eq.mpr hi, Bool.true_and] using he
  have hbL : b < L := Nat.lt_succ_of_le (le_max_left _ _)
  have hcL : c < L := Nat.lt_succ_of_le (le_max_right _ _)
  refine ⟨z.val + t, by omega, dvd_add hz htd, ?_, ?_, ?_⟩
  · rw [hbit b hbL]
    simp [r, Nat.testBit_two_pow_self]
  · rw [hbit c hcL]
    simp [r, Nat.testBit_two_pow_self]
  · intro hb hc
    apply bit_zero_even.mp
    rw [hbit 0 (by dsimp [L]; omega)]
    simp [r, ne_of_gt hb, ne_of_gt hc]

private lemma large_joint {p : ℕ} (hp : p.Prime) {b c : ℕ}
    (h : p = 2 → 0 < b ∧ 0 < c) (B : ℕ) :
    ∃ x > B, 3 ∣ x ∧ p ∣ x ∧ x.testBit b = true ∧ x.testBit c = true := by
  by_cases he : p = 2
  · subst p
    obtain ⟨x, hx, h3, hb, hc, h2⟩ := large_bits (d := 3) (by decide) b c B
    exact ⟨x, hx, h3, h2 (h rfl).1 (h rfl).2, hb, hc⟩
  · obtain ⟨x, hx, hd, hb, hc, _⟩ :=
      large_bits ((show Odd (3 : ℕ) by decide).mul (hp.odd_of_ne_two he)) b c B
    exact ⟨x, hx, (dvd_mul_right 3 p).trans hd, (dvd_mul_left p 3).trans hd, hb, hc⟩

private noncomputable def value (k : ℕ) : ℕ := (terms k).headD 0

private lemma value_zero : value 0 = 3 := rfl

private lemma value_succ (k : ℕ) : value (k + 1) = next (terms k) := rfl

private lemma bounded_list (l : List ℕ) : ∃ B, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max a B, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (hB x hx).trans (le_max_right _ _)

private lemma step_spec (k : ℕ) (hk : 1 < value k) :
    0 < value (k + 1) ∧ value (k + 1) ∉ terms k ∧
      1 < (value (k + 1)).gcd (value k) ∧ value (k + 1) &&& value k ≠ 0 := by
  obtain ⟨p, hp, hpv⟩ := Nat.exists_prime_and_dvd (ne_of_gt hk)
  obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero (by omega : value k ≠ 0)
  obtain ⟨B, hB⟩ := bounded_list (terms k)
  obtain ⟨x, hx, _, hpx, hxb, _⟩ := large_joint hp (b := b) (c := b)
    (fun he => by
      subst p
      exact ⟨bit_ne_zero_of_even hpv hb, bit_ne_zero_of_even hpv hb⟩) B
  have hpos : 0 < x := by omega
  rw [value_succ, next]
  have hnonempty : {m : ℕ | 0 < m ∧ m ∉ terms k ∧
      1 < m.gcd (value k) ∧ m &&& value k ≠ 0}.Nonempty :=
    ⟨x, hpos, fun hm => (not_le_of_gt hx) (hB _ hm),
      gcd_gt_one hp.one_lt hpx hpv hpos, common_bit.mpr ⟨b, hxb, hb⟩⟩
  exact Nat.sInf_mem hnonempty

private lemma value_gt_one (k : ℕ) : 1 < value k := by
  induction k with
  | zero => rw [value_zero]; decide
  | succ k ih =>
      obtain ⟨hpos, _, hg, _⟩ := step_spec k ih
      exact hg.trans_le (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _))

private lemma step (k : ℕ) :
    value (k + 1) ∉ terms k ∧
      1 < (value (k + 1)).gcd (value k) ∧ value (k + 1) &&& value k ≠ 0 :=
  (step_spec k (value_gt_one k)).2

private lemma greedy {k m : ℕ} (hp : 0 < m) (hf : m ∉ terms k)
    (hg : 1 < m.gcd (value k)) (hb : m &&& value k ≠ 0) : value (k + 1) ≤ m := by
  rw [value_succ, next]
  exact Nat.sInf_le ⟨hp, hf, hg, hb⟩

private lemma greedy_shared {k m p b : ℕ} (hp : 1 < p) (hm : 0 < m)
    (hf : m ∉ terms k) (hpm : p ∣ m) (hpk : p ∣ value k)
    (hbm : m.testBit b = true) (hbk : (value k).testBit b = true) :
    value (k + 1) ≤ m :=
  greedy hm hf (gcd_gt_one hp hpm hpk hm) (common_bit.mpr ⟨b, hbm, hbk⟩)

private lemma mem_terms {k x : ℕ} :
    x ∈ terms k ↔ x = 1 ∨ ∃ i ≤ k, x = value i := by
  induction k with
  | zero => simp [terms, value_zero, or_comm]
  | succ k ih =>
      change x ∈ value (k + 1) :: terms k ↔ _
      rw [List.mem_cons, ih]
      constructor
      · rintro (h | h | ⟨i, hi, h⟩)
        · exact Or.inr ⟨k + 1, le_rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩
      · rintro (h | ⟨i, hi, h⟩)
        · exact Or.inr (Or.inl h)
        · obtain hlt | heq := lt_or_eq_of_le hi
          · exact Or.inr (Or.inr ⟨i, by omega, h⟩)
          · exact Or.inl (heq ▸ h)

private lemma value_injective : Function.Injective value := by
  have distinct {i j : ℕ} (hij : i < j) : value i ≠ value j := by
    cases j with
    | zero => omega
    | succ j =>
        intro he
        exact (step j).1 (mem_terms.mpr (Or.inr ⟨i, by omega, he.symm⟩))
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (distinct hij h)
  · exact hij
  · exact False.elim (distinct hij h.symm)

private lemma eventually_gt (B : ℕ) : ∃ N, ∀ k ≥ N, B < value k := by
  have hfin : (value ⁻¹' Set.Iic B).Finite :=
    (Set.finite_Iic B).preimage value_injective.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk => ?_⟩
  by_contra! hv
  have hle : k ≤ N := hN hv
  omega

private def Often (P : ℕ → Prop) : Prop := ∀ N, ∃ k ≥ N, P (value k)

private def Visited (x : ℕ) : Prop := ∃ k, value k = x

private lemma missing_fresh {x : ℕ} (hx : x ≠ 1) (h : ¬ Visited x) (k : ℕ) :
    x ∉ terms k := by
  intro hm
  rcases mem_terms.mp hm with he | ⟨i, _, he⟩
  · exact hx he
  · exact h ⟨i, he.symm⟩

-- A missing number in a recurring class would force an arbitrarily late
-- term at most that number, contrary to injectivity.
private lemma visited_of_often {p b x : ℕ} (hp : 1 < p)
    (ho : Often (fun y => p ∣ y ∧ y.testBit b = true))
    (hpx : p ∣ x) (hxb : x.testBit b = true) : Visited x := by
  have hpos := Nat.ge_two_pow_of_testBit hxb
  have hpow : 0 < 2 ^ b := by positivity
  have hx : 1 < x := hp.trans_le (Nat.le_of_dvd (by omega) hpx)
  by_contra h
  obtain ⟨N, hN⟩ := eventually_gt x
  obtain ⟨k, hk, hpk, hkb⟩ := ho N
  exact (not_le_of_gt (hN (k + 1) (by omega)))
    (greedy_shared hp (by omega) (missing_fresh (by omega) h k) hpx hpk hxb hkb)

private lemma often_of_large_visited {P : ℕ → Prop}
    (h : ∀ B, ∃ x > B, P x ∧ Visited x) : Often P := by
  intro N
  obtain ⟨B, hB⟩ := bounded_list (terms N)
  obtain ⟨x, hx, hPx, k, rfl⟩ := h B
  refine ⟨k, ?_, hPx⟩
  by_contra! hlt
  exact (not_le_of_gt hx) (hB _ (mem_terms.mpr (Or.inr ⟨k, hlt.le, rfl⟩)))

-- The class for prime 3 and bit 1 can intersect every nonempty prime-bit
-- class in arbitrarily large values, including the classes for prime 2.
private lemma all_visited_of_often {p b : ℕ} (hp : p.Prime)
    (ho : Often (fun y => p ∣ y ∧ y.testBit b = true)) {m : ℕ} (hm : 1 < m) :
    Visited m := by
  have h3 : Often (fun y => 3 ∣ y ∧ y.testBit 1 = true) := by
    apply often_of_large_visited
    intro B
    obtain ⟨x, hx, h3x, hpx, hxb, hx1⟩ := large_joint hp (b := b) (c := 1)
      (fun he => by
        obtain ⟨k, _, hk, hkb⟩ := ho 0
        rw [he] at hk
        exact ⟨bit_ne_zero_of_even hk hkb, by decide⟩) B
    exact ⟨x, hx, ⟨h3x, hx1⟩, visited_of_often hp.one_lt ho hpx hxb⟩
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (ne_of_gt hm)
  obtain ⟨c, hmc⟩ := Nat.exists_testBit_of_ne_zero (by omega : m ≠ 0)
  apply visited_of_often hq.one_lt _ hqm hmc
  apply often_of_large_visited
  intro B
  obtain ⟨x, hx, h3x, hqx, hx1, hxc⟩ := large_joint hq (b := 1) (c := c)
    (fun he => by
      rw [he] at hqm
      exact ⟨by decide, bit_ne_zero_of_even hqm hmc⟩) B
  exact ⟨x, hx, ⟨hqx, hxc⟩, visited_of_often (by decide : 1 < 3) h3 h3x hx1⟩

private lemma not_often {P : ℕ → Prop} (h : ¬ Often P) :
    ∃ N, ∀ k ≥ N, ¬ P (value k) := by
  unfold Often at h
  push Not at h
  exact h

private lemma uniform_late {P : ℕ → ℕ → Prop}
    (h : ∀ b, ∃ N, ∀ k ≥ N, P b k) (B : ℕ) :
    ∃ N, ∀ k ≥ N, ∀ b ≤ B, P b k := by
  induction B with
  | zero =>
      obtain ⟨N, hN⟩ := h 0
      exact ⟨N, fun k hk b hb => (Nat.eq_zero_of_le_zero hb).symm ▸ hN k hk⟩
  | succ B ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨N, hN⟩ := h (B + 1)
      refine ⟨max M N, fun k hk b hb => ?_⟩
      obtain hlt | rfl := lt_or_eq_of_le hb
      · exact hM k ((le_max_left _ _).trans hk) b (by omega)
      · exact hN k ((le_max_right _ _).trans hk)

private lemma dvd_two_pow {b : ℕ} (hb : 0 < b) : 2 ∣ (2 : ℕ) ^ b := by
  simpa only [pow_one] using pow_dvd_pow (2 : ℕ) (show 1 ≤ b by omega)

private lemma prime_eq_of_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ∣ q) : p = q :=
  ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one

private lemma dvd_two_of_neighbor_power {b x : ℕ} (h : 1 < x.gcd (2 ^ b)) :
    2 ∣ x := by
  obtain ⟨p, hp, hpx, hpb⟩ := shared_prime h
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hpb
  have hjpos : 0 < j := by
    by_contra! hjle
    have he : j = 0 := by omega
    exact hp.ne_one (by simpa [he] using hj)
  rw [hj] at hpx
  exact (dvd_two_pow hjpos).trans hpx

-- From a power of two, the least possible fresh neighbor is the power plus two
-- if that number is still available.
private lemma missing_power {b : ℕ} (hb : 1 < b) (hm : ¬ Visited (2 ^ b + 2)) :
    ¬ Visited (2 ^ b) := by
  rintro ⟨k, hk⟩
  have hpow : b < (2 : ℕ) ^ b := Nat.lt_two_pow_self
  have hd := dvd_two_pow (show 0 < b by omega)
  have hbit : (2 ^ b + 2 : ℕ).testBit b = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega : 2 < (2 : ℕ) ^ b)]
    rfl
  have hle : value (k + 1) ≤ 2 ^ b + 2 :=
    greedy_shared (by decide : 1 < 2) (by omega) (missing_fresh (by omega) hm k)
      (dvd_add hd (dvd_refl _)) (hk.symm ▸ hd) hbit (hk.symm ▸ Nat.testBit_two_pow_self)
  have hg := (step k).2.1
  rw [hk] at hg
  have h2 := dvd_two_of_neighbor_power hg
  obtain ⟨c, hcnext, hcprev⟩ := common_bit.mp (step k).2.2
  rw [hk, Nat.testBit_two_pow] at hcprev
  have hcb : b = c := of_decide_eq_true hcprev
  subst c
  have hge := Nat.ge_two_pow_of_testBit hcnext
  have hne : value (k + 1) ≠ 2 ^ b := by
    intro he
    have hindex := value_injective (he.trans hk.symm)
    omega
  have hmodNext := Nat.dvd_iff_mod_eq_zero.mp h2
  have hmodPower := Nat.dvd_iff_mod_eq_zero.mp hd
  exact hm ⟨k + 1, by omega⟩

-- Occurrences of even numbers with bounded bit positions can be excluded from
-- one tail. Powers of two then exclude the remaining even numbers in that tail.
private lemma eventually_odd
    (h : ∀ p, p.Prime → ∀ b, ¬ Often (fun y => p ∣ y ∧ y.testBit b = true)) :
    ∃ N, ∀ k ≥ N, Odd (value k) := by
  obtain ⟨M, hM⟩ := not_often (h 2 Nat.prime_two 1)
  obtain ⟨B, hB⟩ := bounded_list (terms M)
  have hmissing (b : ℕ) (hb : B + 2 ≤ b) : ¬ Visited (2 ^ b) := by
    apply missing_power (by omega)
    rintro ⟨k, hk⟩
    by_cases hkm : M ≤ k
    · apply hM k hkm
      rw [hk, Nat.testBit_two_pow_add_gt (show 1 < b by omega)]
      exact ⟨dvd_add (dvd_two_pow (by omega)) (dvd_refl _), rfl⟩
    · have hx := hB (value k) (mem_terms.mpr (Or.inr ⟨k, by omega, rfl⟩))
      have hpow : b < (2 : ℕ) ^ b := Nat.lt_two_pow_self
      omega
  obtain ⟨N, hN⟩ := uniform_late (fun b => not_often (h 2 Nat.prime_two b)) (B + 2)
  refine ⟨N, fun k hk => ?_⟩
  by_contra hodd
  have h2 : 2 ∣ value k := by
    rw [Nat.odd_iff] at hodd
    apply Nat.dvd_of_mod_eq_zero
    have := Nat.mod_lt (value k) (by decide : 0 < 2)
    omega
  let hex : ∃ b, (value k).testBit b = true :=
    Nat.exists_testBit_of_ne_zero (by have := value_gt_one k; omega)
  let b := Nat.find hex
  have hbit : (value k).testBit b = true := Nat.find_spec hex
  have hb : B + 2 ≤ b := by
    by_contra! hb
    exact hN k hk b hb.le ⟨h2, hbit⟩
  have hpow : b < (2 : ℕ) ^ b := Nat.lt_two_pow_self
  have hm := hmissing b hb
  have hle : value (k + 1) ≤ 2 ^ b :=
    greedy_shared (by decide : 1 < 2) (by omega) (missing_fresh (by omega) hm k)
      (dvd_two_pow (by omega)) h2 Nat.testBit_two_pow_self hbit
  obtain ⟨c, hcnext, hcprev⟩ := common_bit.mp (step k).2.2
  have hbc : b ≤ c := Nat.find_min' hex hcprev
  have hge := (Nat.pow_le_pow_right (by decide : 0 < 2) hbc).trans
    (Nat.ge_two_pow_of_testBit hcnext)
  exact hm ⟨k + 1, le_antisymm hle hge⟩

private lemma two_not_dvd_odd {x : ℕ} (h : Odd x) : ¬ 2 ∣ x := by
  intro hm
  have hzero := bit_zero_even.mpr hm
  rw [bit_zero_odd.mpr h] at hzero
  contradiction

private lemma fresh_of_new_prime {p k m : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (hnew : ∀ j ≤ k, ¬ p ∣ value j) : m ∉ terms k := by
  intro hx
  rcases mem_terms.mp hx with rfl | ⟨j, hj, rfl⟩
  · exact hp.not_dvd_one hm
  · exact hnew j hj hm

-- In an odd tail, the first multiple of a new prime p has the form q * p,
-- with q a prime shared with its predecessor. The following term is p,
-- and either q is 3 or the term after p is 3 * p.
private lemma new_odd_prime_forces_three {i p : ℕ} (hp : p.Prime)
    (hpnext : p ∣ value (i + 1)) (hnew : ∀ j ≤ i, ¬ p ∣ value j)
    (hodd : ∀ j ≥ i, Odd (value j)) : ∃ j ≥ i, 3 ∣ value j := by
  obtain ⟨q, hq, hqy, hqx⟩ := shared_prime (step i).2.1
  have hqp : q ≠ p := fun he => hnew i le_rfl (he ▸ hqx)
  have hqodd := hq.odd_of_ne_two (fun he => two_not_dvd_odd (hodd i le_rfl) (he ▸ hqx))
  have hpodd := hp.odd_of_ne_two
    (fun he => two_not_dvd_odd (hodd (i + 1) (by omega)) (he ▸ hpnext))
  have hprod : value (i + 1) = q * p := by
    have hd : q * p ∣ value (i + 1) :=
      ((Nat.coprime_primes hq hp).mpr hqp).mul_dvd_of_dvd_of_dvd hqy hpnext
    have hle : value (i + 1) ≤ q * p :=
      greedy_shared hq.one_lt (Nat.mul_pos hq.pos hp.pos)
        (fresh_of_new_prime hp (dvd_mul_left p q) hnew) (dvd_mul_right q p) hqx
        (bit_zero_odd.mpr (hqodd.mul hpodd)) (bit_zero_odd.mpr (hodd i le_rfl))
    have hpos : 0 < value (i + 1) := by have := value_gt_one (i + 1); omega
    exact le_antisymm hle (Nat.le_of_dvd hpos hd)
  by_cases hq3 : q = 3
  · exact ⟨i + 1, by omega, hq3 ▸ hqy⟩
  have hlt : p < q * p := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hq.one_lt hp.pos
  have hpfresh : p ∉ terms (i + 1) := by
    intro hm
    change p ∈ value (i + 1) :: terms i at hm
    rcases List.mem_cons.mp hm with he | hm
    · rw [hprod] at he
      omega
    · exact fresh_of_new_prime hp (dvd_refl p) hnew hm
  have hfollowing : value (i + 2) = p := by
    have hle : value (i + 2) ≤ p :=
      greedy_shared hp.one_lt hp.pos hpfresh
        (dvd_refl p) hpnext (bit_zero_odd.mpr hpodd)
        (bit_zero_odd.mpr (hodd (i + 1) (by omega)))
    obtain ⟨r, hr, hrz, hry⟩ := shared_prime (step (i + 1)).2.1
    rw [hprod] at hry
    rcases hr.dvd_mul.mp hry with hrq | hrp
    · have hrq' := prime_eq_of_dvd_prime hr hq hrq
      have hf : value (i + 2) ∉ terms i :=
        fun hm => (step (i + 1)).1 (List.mem_cons_of_mem _ hm)
      have hle' : value (i + 1) ≤ value (i + 2) :=
        greedy_shared hq.one_lt (by have := value_gt_one (i + 2); omega) hf
          (hrq' ▸ hrz) hqx (bit_zero_odd.mpr (hodd (i + 2) (by omega)))
          (bit_zero_odd.mpr (hodd i le_rfl))
      omega
    · have hrp' := prime_eq_of_dvd_prime hr hp hrp
      exact le_antisymm hle (Nat.le_of_dvd (by have := value_gt_one (i + 2); omega)
        (hrp' ▸ hrz))
  have hf : 3 * p ∉ terms (i + 2) := by
    intro hx
    rcases mem_terms.mp hx with h1 | ⟨j, hj, he⟩
    · have := hp.two_le
      omega
    · by_cases hji : j ≤ i
      · exact hnew j hji (he ▸ dvd_mul_left p 3)
      · have hcases : j = i + 1 ∨ j = i + 2 := by omega
        rcases hcases with rfl | rfl
        · rw [hprod] at he
          exact hq3 ((Nat.eq_of_mul_eq_mul_right hp.pos he).symm)
        · rw [hfollowing] at he
          have := hp.two_le
          omega
  have hle : value (i + 3) ≤ 3 * p :=
    greedy_shared hp.one_lt (by have := hp.pos; omega) hf (dvd_mul_left p 3)
      (hfollowing.symm ▸ dvd_refl p) (bit_zero_odd.mpr ((show Odd (3 : ℕ) by decide).mul hpodd))
      (bit_zero_odd.mpr (hodd (i + 2) (by omega)))
  obtain ⟨r, hr, hrz, hrp⟩ := shared_prime (step (i + 2)).2.1
  rw [hfollowing] at hrp
  have hpz : p ∣ value (i + 3) := (prime_eq_of_dvd_prime hr hp hrp) ▸ hrz
  obtain ⟨j, hj⟩ := hpz
  have hle' : j ≤ 3 :=
    Nat.le_of_mul_le_mul_left (by simpa only [hj, Nat.mul_comm 3 p] using hle) hp.pos
  refine ⟨i + 3, by omega, ?_⟩
  interval_cases j
  · have := value_gt_one (i + 3)
    simp only [mul_zero] at hj
    omega
  · rw [mul_one] at hj
    have := value_injective (hj.trans hfollowing.symm)
    omega
  · exact False.elim (two_not_dvd_odd (hodd (i + 3) (by omega)) (hj.symm ▸ dvd_mul_left 2 p))
  · exact hj.symm ▸ dvd_mul_left 3 p

-- Without a recurring pair, late odd terms avoid every fixed finite set of
-- primes. Choose a prime larger than all the values before the odd tail.
private lemma recurring_pair :
    ∃ p b : ℕ, p.Prime ∧ Often (fun y => p ∣ y ∧ y.testBit b = true) := by
  classical
  by_contra h
  have hnone (p : ℕ) (hp : p.Prime) (b : ℕ) :
      ¬ Often (fun y => p ∣ y ∧ y.testBit b = true) :=
    fun ho => h ⟨p, b, hp, ho⟩
  obtain ⟨O, hO⟩ := eventually_odd hnone
  obtain ⟨M, hM⟩ := not_often (hnone 3 (by decide) 0)
  let L := max O M
  obtain ⟨B, hB⟩ := bounded_list (terms L)
  have havoid (q : ℕ) :
      ∃ N, ∀ k ≥ N, ¬ (q.Prime ∧ q ∣ value k ∧ (value k).testBit 0 = true) := by
    by_cases hq : q.Prime
    · obtain ⟨N, hN⟩ := not_often (hnone q hq 0)
      exact ⟨N, fun k hk hqk => hN k hk hqk.2⟩
    · exact ⟨0, fun _ _ hqk => hq hqk.1⟩
  obtain ⟨N, hN⟩ := uniform_late havoid B
  let k := max L N
  have hL : L ≤ k := le_max_left _ _
  have hNk : N ≤ k := le_max_right _ _
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (ne_of_gt (value_gt_one k))
  have hbig : B < p := by
    by_contra! hle
    exact hN k hNk p hle ⟨hp, hpk, bit_zero_odd.mpr (hO k ((le_max_left _ _).trans hL))⟩
  let hex : ∃ j, p ∣ value j := ⟨k, hpk⟩
  have hfirst : L < Nat.find hex := by
    by_contra! hle
    have hv := hB _ (mem_terms.mpr (Or.inr ⟨Nat.find hex, hle, rfl⟩))
    have hpos : 0 < value (Nat.find hex) := by have := value_gt_one (Nat.find hex); omega
    exact (not_le_of_gt hbig) ((Nat.le_of_dvd hpos (Nat.find_spec hex)).trans hv)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by omega)
  have hLi : L ≤ i := by omega
  have hpi : p ∣ value (i + 1) := by simpa only [hi, Nat.succ_eq_add_one] using Nat.find_spec hex
  have hnew (j : ℕ) (hj : j ≤ i) : ¬ p ∣ value j := by
    intro hd
    have := Nat.find_min' hex hd
    omega
  have ho (j : ℕ) (hj : i ≤ j) : Odd (value j) :=
    hO j ((le_max_left _ _).trans (hLi.trans hj))
  obtain ⟨j, hj, h3⟩ := new_odd_prime_forces_three hp hpi hnew ho
  exact hM j ((le_max_right _ _).trans (hLi.trans hj)) ⟨h3, bit_zero_odd.mpr (ho j hj)⟩

private lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms, List.length_cons, ih]

private lemma a_one : a 1 = 1 := rfl

private lemma a_add_two (k : ℕ) : a (k + 2) = value k := by
  have hsub : k + 2 - 1 = k + 1 := by omega
  unfold a
  rw [hsub, List.getD_reverse (k + 1) (by rw [terms_length]; omega), terms_length]
  have hindex : k + 1 + 2 - 1 - (k + 1) = 1 := by omega
  rw [hindex, terms, List.getD_cons_succ]
  cases k <;> rfl

private lemma index_cases {n : ℕ} (hn : 1 ≤ n) : n = 1 ∨ ∃ k, n = k + 2 := by
  by_cases h : n = 1
  · exact Or.inl h
  · exact Or.inr ⟨n - 2, by omega⟩

private lemma bijective : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ a n
    rcases index_cases hn with rfl | ⟨k, rfl⟩
    · rw [a_one]
    · rw [a_add_two]; exact (value_gt_one k).le
  · intro n hn m hm he
    rcases index_cases hn with rfl | ⟨i, rfl⟩ <;>
      rcases index_cases hm with rfl | ⟨j, rfl⟩
    · rfl
    · rw [a_one, a_add_two] at he
      have := value_gt_one j
      omega
    · rw [a_one, a_add_two] at he
      have := value_gt_one i
      omega
    · rw [a_add_two, a_add_two] at he
      rw [value_injective he]
  · intro m hm
    change 1 ≤ m at hm
    by_cases h : m = 1
    · exact ⟨1, by change 1 ≤ 1; rfl, a_one.trans h.symm⟩
    · obtain ⟨p, b, hp, ho⟩ := recurring_pair
      obtain ⟨k, hk⟩ := all_visited_of_often hp ho (by omega : 1 < m)
      exact ⟨k + 2, by change 1 ≤ k + 2; omega, (a_add_two k).trans hk⟩

end Proof_S_oeis_a353989

theorem OMA.solution : type_of% @OMA.S_oeis_a353989.main := by
  exact Proof_S_oeis_a353989.bijective
