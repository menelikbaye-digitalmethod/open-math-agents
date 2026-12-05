import OMAStatements.S_oeis_a358214
import Mathlib

namespace OMA.P_oeis_a358214

open OMA.S_oeis_a358214

private theorem prime_p (i : ℕ) : (p i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem p_mono : StrictMono p :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem p_zero : p 0 = 2 := Nat.nth_prime_zero_eq_two

private theorem p_one : p 1 = 3 := Nat.nth_prime_one_eq_three

private theorem p_two : p 2 = 5 := Nat.nth_prime_two_eq_five

private theorem p_pos (i : ℕ) : 0 < p i := (prime_p i).pos

private theorem p_ge (i : ℕ) : 2 ≤ p i := (prime_p i).two_le

private theorem primorial_zero : baseProduct 0 = 1 := by simp [baseProduct]

private theorem primorial_succ (i : ℕ) : baseProduct (i + 1) = baseProduct i * p i := by
  simp [baseProduct, Finset.prod_range_succ]

private theorem primorial_one : baseProduct 1 = 2 := by
  rw [primorial_succ 0, primorial_zero, p_zero, one_mul]

private theorem primorial_pos (i : ℕ) : 0 < baseProduct i :=
  Finset.prod_pos fun j _ => p_pos j

private theorem primorial_mono : StrictMono baseProduct := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [primorial_succ]
  have hp := p_ge i
  have hi := primorial_pos i
  nlinarith

private theorem primorial_dvd {i j : ℕ} (h : i ≤ j) : baseProduct i ∣ baseProduct j := by
  apply Finset.prod_dvd_prod_of_subset
  exact Finset.range_mono h

private theorem p_dvd_primorial {i j : ℕ} (h : i < j) : p i ∣ baseProduct j :=
  Finset.dvd_prod_of_mem p (Finset.mem_range.mpr h)

private theorem digit_zero_of_lt {y i : ℕ} (h : y < baseProduct i) : digit y i = 0 := by
  simp [digit, Nat.div_eq_of_lt h]

private theorem digit_zero_of_dvd {y i : ℕ} (h : baseProduct (i + 1) ∣ y) :
    digit y i = 0 := by
  rw [primorial_succ] at h
  obtain ⟨c, rfl⟩ := h
  rw [digit, show baseProduct i * p i * c = (p i * c) * baseProduct i by ring,
    Nat.mul_div_left _ (primorial_pos i), Nat.mul_mod_right]

/-- The lower digits of a number are unchanged by translating by a multiple of the block size. -/
private theorem digit_low {i j q r : ℕ} (hji : j < i) :
    digit (q * baseProduct i + r) j = digit r j := by
  obtain ⟨c, hc⟩ := primorial_dvd (Nat.succ_le_of_lt hji)
  rw [primorial_succ] at hc
  unfold digit
  rw [show q * baseProduct i + r = r + (q * c * p j) * baseProduct j by rw [hc]; ring,
    Nat.add_mul_div_right _ _ (primorial_pos j), Nat.add_mod,
    show q * c * p j % p j = 0 from Nat.mul_mod_left _ _, Nat.add_zero, Nat.mod_mod]

/-- Higher places depend only on the block quotient. -/
private theorem digit_high {i j q r : ℕ} (hij : i ≤ j) (hr : r < baseProduct i) :
    digit (q * baseProduct i + r) j = digit (q * baseProduct i) j := by
  obtain ⟨c, hc⟩ := primorial_dvd hij
  have div_eq : ∀ v < baseProduct i, (q * baseProduct i + v) / baseProduct i = q := by
    intro v hv
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (primorial_pos i), Nat.div_eq_of_lt hv,
      Nat.zero_add]
  have hq := div_eq 0 (primorial_pos i)
  rw [Nat.add_zero] at hq
  simp only [digit, hc, ← Nat.div_div_eq_div_mul, div_eq r hr, hq]

private theorem clear_place {x i q : ℕ} (hq : q < p i)
    (h : p i ∣ x → q = 0) : Clear x (q * baseProduct i) := by
  intro j hd
  rcases lt_trichotomy j i with hj | heq | hj
  · exact digit_zero_of_dvd ((primorial_dvd (Nat.succ_le_of_lt hj)).trans (dvd_mul_left _ _))
  · subst j
    simpa [digit, Nat.mul_div_left _ (primorial_pos i), Nat.mod_eq_of_lt hq] using h hd
  · apply digit_zero_of_lt
    calc
      q * baseProduct i < p i * baseProduct i := Nat.mul_lt_mul_of_pos_right hq (primorial_pos i)
      _ = baseProduct (i + 1) := by rw [primorial_succ, Nat.mul_comm]
      _ ≤ baseProduct j := primorial_mono.monotone (Nat.succ_le_of_lt hj)

private theorem clear_zero (x : ℕ) : Clear x 0 := by
  intro i _
  exact digit_zero_of_lt (primorial_pos i)

private theorem one_lt_p (i : ℕ) : 1 < p i := p_ge i

private theorem clear_primorial {x i : ℕ} (h : ¬p i ∣ x) : Clear x (baseProduct i) := by
  simpa using clear_place (x := x) (q := 1) (one_lt_p i) (fun hd => (h hd).elim)

private theorem next_le {x y : ℕ} (hxy : x ≤ y) (h : Clear x y) : next x ≤ y :=
  Nat.sInf_le (s := {v : ℕ | x ≤ v ∧ Clear x v}) ⟨hxy, h⟩

private theorem next_spec (x : ℕ) : x ≤ next x ∧ Clear x (next x) := by
  apply Nat.sInf_mem (s := {v : ℕ | x ≤ v ∧ Clear x v})
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · exact ⟨0, le_rfl, clear_zero _⟩
  · have hp : x < p x := by
      have h := Nat.add_two_le_nth_prime x
      change x + 2 ≤ p x at h
      omega
    exact ⟨baseProduct x, primorial_mono.id_le x, clear_primorial fun hd =>
      (not_le_of_gt hp) (Nat.le_of_dvd hx hd)⟩

private theorem next_zero : next 0 = 0 :=
  Nat.eq_zero_of_le_zero (next_le (le_refl 0) (clear_zero 0))

/-- If all places between two primorials are forbidden, a clear value below the larger
primorial also lies below the smaller one. -/
private theorem clear_lt_of_forbidden {x y i j : ℕ} (hji : j ≤ i)
    (hy : y < baseProduct i) (h : ∀ k, j ≤ k → k < i → p k ∣ x)
    (hc : Clear x y) : y < baseProduct j := by
  induction i with
  | zero => simpa [Nat.eq_zero_of_le_zero hji] using hy
  | succ i ih =>
    rcases eq_or_lt_of_le hji with rfl | hji
    · exact hy
    · apply ih (Nat.le_of_lt_succ hji) _ (fun k hkj hki => h k hkj (hki.trans i.lt_succ_self))
      have ha : y / baseProduct i < p i := by
        apply (Nat.div_lt_iff_lt_mul (primorial_pos i)).2
        simpa [primorial_succ, Nat.mul_comm] using hy
      have hb := hc i (h i (Nat.le_of_lt_succ hji) i.lt_succ_self)
      rw [digit, Nat.mod_eq_of_lt ha] at hb
      exact (Nat.div_eq_zero_iff_lt (primorial_pos i)).mp hb

private def IsRecord (x : ℕ) : Prop := ∀ z < x, gap z < gap x

/-- For a positive record, the next clear number is a primorial. If the jump ends at any
other block boundary, the remainder in that block already makes at least as large a jump. -/
private theorem record_ends_at_primorial {x : ℕ} (hx : 0 < x) (hrec : IsRecord x) :
    ∃ i, next x = baseProduct i := by
  classical
  let y := next x
  have hy : x < y := by
    have hz := hrec 0 hx
    have hgap : gap 0 = 0 := by simp [gap, next_zero]
    rw [hgap, gap] at hz
    omega
  have hypos : 0 < y := hx.trans hy
  have hex : ∃ i : ℕ, ¬ baseProduct (i + 1) ∣ y := by
    refine ⟨y, ?_⟩
    exact fun hd => (not_le_of_gt ((Nat.lt_succ_self y).trans_le
      (primorial_mono.id_le (y + 1)))) (Nat.le_of_dvd hypos hd)
  let i := Nat.find hex
  have hi : ¬ baseProduct (i + 1) ∣ y := Nat.find_spec hex
  have hd : baseProduct i ∣ y := by
    by_cases hz : i = 0
    · simp [hz, primorial_zero]
    · have hlt : i - 1 < i := by omega
      have hmin := not_not.mp (Nat.find_min hex hlt)
      simpa [show i - 1 + 1 = i by omega] using hmin
  obtain ⟨t, ht⟩ := hd
  let q := t - 1
  let b := baseProduct i
  have hb : 0 < b := primorial_pos i
  have htpos : 0 < t := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ht
    omega
  have htq : t = q + 1 := by omega
  have hyt : y = (q + 1) * b := by simpa [b, ← htq, Nat.mul_comm] using ht
  have htmod : t % p i ≠ 0 := by
    intro h
    apply hi
    rw [primorial_succ, ht]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h)
  have hdigit : digit y i = t % p i := by
    rw [digit, ht, Nat.mul_div_right _ hb]
  have hallowed : ¬p i ∣ x := fun h => htmod (hdigit ▸ (next_spec x).2 i h)
  have hdiv : q / p i = t / p i := by
    have htdecomp := Nat.div_add_mod' t (p i)
    have htrem : t % p i - 1 < p i := by
      have := Nat.mod_lt t (p_pos i)
      omega
    have hq : q = t / p i * p i + (t % p i - 1) := by omega
    rw [hq, Nat.add_comm, Nat.add_mul_div_right _ _ (p_pos i), Nat.div_eq_of_lt htrem,
      Nat.zero_add]
  have hblock : Clear x (q * b) := by
    intro j hj
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact digit_zero_of_dvd ((primorial_dvd (Nat.succ_le_of_lt hji)).trans (dvd_mul_left _ _))
    · exact (hallowed hj).elim
    · obtain ⟨c, hc⟩ := primorial_dvd (Nat.succ_le_of_lt hij)
      rw [primorial_succ] at hc
      have hquot (u : ℕ) : (u * b) / baseProduct j = (u / p i) / c := by
        rw [hc, show baseProduct i * p i * c = b * (p i * c) by simp [b, Nat.mul_assoc],
          ← Nat.div_div_eq_div_mul, Nat.mul_div_left _ hb, ← Nat.div_div_eq_div_mul]
      have he : digit (q * b) j = digit y j := by
        rw [digit, digit, hyt, hquot, hquot, ← htq, hdiv]
      rw [he]
      exact (next_spec x).2 j hj
  have hxb : q * b < x := by
    by_contra! h
    have hl := next_le h hblock
    change y ≤ q * b at hl
    rw [hyt, Nat.add_mul, Nat.one_mul] at hl
    omega
  let r := x - q * b
  have hrpos : 0 < r := by omega
  have hxr : x = q * b + r := by omega
  have hrlt : r < b := by
    rw [hyt, Nat.add_mul, Nat.one_mul] at hy
    omega
  have hnext_r : b ≤ next r := by
    by_contra! hz
    have hgood : Clear x (q * b + next r) := by
      intro j hj
      by_cases hji : j < i
      · rw [digit_low hji]
        apply (next_spec r).2 j
        have hd := (p_dvd_primorial hji).trans (dvd_mul_left b q)
        exact (Nat.dvd_add_iff_right hd).2 (hxr ▸ hj)
      · rw [digit_high (Nat.le_of_not_gt hji) hz]
        exact hblock j hj
    have hxmin : x ≤ q * b + next r := by
      rw [hxr]
      exact Nat.add_le_add_left (next_spec r).1 _
    have hle := next_le hxmin hgood
    change y ≤ _ at hle
    rw [hyt, Nat.add_mul, Nat.one_mul] at hle
    omega
  have hgap : gap x ≤ gap r := by
    unfold gap
    change y - x ≤ next r - r
    rw [hyt, Nat.add_mul, Nat.one_mul]
    omega
  have : q = 0 := by
    by_contra hq
    have hmul := Nat.mul_pos (Nat.pos_of_ne_zero hq) hb
    exact (not_lt_of_ge hgap) (hrec r (by omega))
  exact ⟨i, by simpa [this, b] using hyt⟩


/-- The first positive start whose least clear endpoint reaches the given primorial. -/
private noncomputable def threshold (i : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ baseProduct i ≤ next x}

private theorem threshold_spec (i : ℕ) : 0 < threshold i ∧ baseProduct i ≤ next (threshold i) :=
  Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ baseProduct i ≤ next x})
    ⟨baseProduct i, primorial_pos i, (next_spec _).1⟩

private theorem threshold_le {i u : ℕ} (hu : 0 < u) (hn : baseProduct i ≤ next u) :
    threshold i ≤ u :=
  Nat.sInf_le (s := {x : ℕ | 0 < x ∧ baseProduct i ≤ next x}) ⟨hu, hn⟩

private theorem threshold_le_of_forbidden {i j u : ℕ} (hji : j ≤ i) (hu : baseProduct j ≤ u)
    (hd : ∀ k, j ≤ k → k < i → p k ∣ u) : threshold i ≤ u := by
  apply threshold_le ((primorial_pos j).trans_le hu)
  by_contra! hn
  exact (not_lt_of_ge (hu.trans (next_spec u).1))
    (clear_lt_of_forbidden hji hn hd (next_spec u).2)

/-- A positive multiple of d at distance less than d above a positive lower bound. -/
private theorem exists_multiple_in_interval {d L : ℕ} (hd : 0 < d) (hL : 0 < L) :
    ∃ u, d ∣ u ∧ L ≤ u ∧ u < L + d := by
  refine ⟨d * ((L - 1) / d + 1), dvd_mul_right _ _, ?_, ?_⟩
  all_goals
    rw [Nat.mul_add, Nat.mul_one]
    have h := Nat.div_add_mod (L - 1) d
    have hm := Nat.mod_lt (L - 1) hd
    omega

private theorem larger_prime_gap {j i : ℕ} (hj : 2 ≤ j) (hji : j < i) :
    p j + 2 ≤ p i := by
  have hpj : 5 ≤ p j := p_two ▸ p_mono.monotone hj
  have hlt := p_mono hji
  have ho := (prime_p j).eq_two_or_odd
  have hi := (prime_p i).eq_two_or_odd
  omega

/-- If the first start blocked below primorial i were also divisible by its next prime,
one could divide out that prime and forbid the highest remaining allowed digit at a smaller start. -/
private theorem threshold_coprime_place (i : ℕ) : ¬ p i ∣ threshold i := by
  classical
  let x := threshold i
  have hx : 0 < x := (threshold_spec i).1
  intro hpi
  change p i ∣ x at hpi
  obtain ⟨d, hxd⟩ := hpi
  have hd : 0 < d := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hxd
    omega
  have hforbid (k : ℕ) (hk : k < i) (hxk : p k ∣ x) : p k ∣ d := by
    rw [hxd] at hxk
    rcases (prime_p k).dvd_mul.mp hxk with h | h
    · exact ((ne_of_lt (p_mono hk)) ((Nat.prime_dvd_prime_iff_eq (prime_p k) (prime_p i)).mp h)).elim
    · exact h
  let allowed := (Finset.range i).filter fun j => ¬p j ∣ x
  by_cases ha : allowed.Nonempty
  · let j := allowed.max' ha
    have hjmem : j ∈ allowed := Finset.max'_mem allowed ha
    have hji : j < i := Finset.mem_range.mp (Finset.mem_filter.mp hjmem).1
    have hjallowed : ¬p j ∣ x := (Finset.mem_filter.mp hjmem).2
    have hupper (k : ℕ) (hjk : j < k) (hki : k < i) : p k ∣ d := by
      apply hforbid k hki
      by_contra hn
      have hkm : k ∈ allowed := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki, hn⟩
      exact (not_le_of_gt hjk) (Finset.le_max' allowed k hkm)
    have hprodpos : 0 < d * p j := Nat.mul_pos hd (p_pos j)
    have hprodlt : d * p j < x := by
      rw [hxd, Nat.mul_comm (p i) d]
      exact Nat.mul_lt_mul_of_pos_left (p_mono hji) hd
    have hsmall : (p j - 1) * baseProduct j < x := by
      by_contra! h
      have hq : p j - 1 < p j := by have := p_pos j; omega
      have hg := clear_place (x := x) (i := j) hq (fun h => (hjallowed h).elim)
      have hc := next_le h hg
      have hilo := (threshold_spec i).2
      change baseProduct i ≤ next x at hilo
      have hlt : (p j - 1) * baseProduct j < baseProduct i := by
        calc
          (p j - 1) * baseProduct j < p j * baseProduct j :=
            Nat.mul_lt_mul_of_pos_right hq (primorial_pos j)
          _ = baseProduct (j + 1) := by rw [primorial_succ, Nat.mul_comm]
          _ ≤ baseProduct i := primorial_mono.monotone (Nat.succ_le_of_lt hji)
      omega
    have hex : ∃ u, d * p j ∣ u ∧ baseProduct j ≤ u ∧ u < x := by
      by_cases hj : 2 ≤ j
      · have hpj : 5 ≤ p j := p_two ▸ p_mono.monotone hj
        have hroom : baseProduct j + d * p j ≤ x := by
          by_contra! hnr
          have hlow : 2 * d + d * p j ≤ x := by
            calc
              2 * d + d * p j = d * (p j + 2) := by ring
              _ ≤ d * p i := Nat.mul_le_mul_left d (larger_prime_gap hj hji)
              _ = x := by rw [hxd, Nat.mul_comm]
          have htwod : 2 * d ≤ baseProduct j := by omega
          have hcoef : p j ≤ 2 * (p j - 2) := by omega
          have hdp : d * p j ≤ baseProduct j * (p j - 2) := by
            calc
              d * p j ≤ d * (2 * (p j - 2)) := Nat.mul_le_mul_left d hcoef
              _ = (2 * d) * (p j - 2) := by ring
              _ ≤ baseProduct j * (p j - 2) := Nat.mul_le_mul_right _ htwod
          have heq : baseProduct j + baseProduct j * (p j - 2) =
              (p j - 1) * baseProduct j := by
            calc
              baseProduct j + baseProduct j * (p j - 2) =
                baseProduct j * (1 + (p j - 2)) := by simp [Nat.mul_add]
              _ = (p j - 1) * baseProduct j := by
                rw [show 1 + (p j - 2) = p j - 1 by omega, Nat.mul_comm]
          omega
        obtain ⟨u, hdu, hu, hux⟩ := exists_multiple_in_interval hprodpos (primorial_pos j)
        exact ⟨u, hdu, hu, hux.trans_le hroom⟩
      · have hcases : j = 0 ∨ j = 1 := by omega
        refine ⟨d * p j, dvd_refl _, ?_, hprodlt⟩
        rcases hcases with h | h
        · rw [h, primorial_zero]
          exact Nat.succ_le_of_lt (h ▸ hprodpos)
        · rw [h, primorial_one, p_one]
          omega
    obtain ⟨u, hu, hju, hux⟩ := hex
    have htu := threshold_le_of_forbidden hji.le hju (fun k hjk hki => by
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact (dvd_mul_left _ _).trans hu
      · exact ((hupper k hlt hki).trans (dvd_mul_right _ _)).trans hu)
    exact (not_le_of_gt hux) htu
  · have hcancel : ∀ k < i, p k ∣ d := by
      intro k hk
      apply hforbid k hk
      by_contra hn
      exact ha ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hn⟩⟩
    have htd := threshold_le_of_forbidden (Nat.zero_le i)
      (show baseProduct 0 ≤ d by rw [primorial_zero]; omega) (fun k _ hk => hcancel k hk)
    have hdx : d < x := by
      rw [hxd]
      simpa using Nat.mul_lt_mul_of_pos_right (one_lt_p i) hd
    exact (not_le_of_gt hdx) htd

private theorem next_threshold (i : ℕ) : next (threshold i) = baseProduct i := by
  have hu : threshold i ≤ baseProduct i :=
    threshold_le (primorial_pos i) (next_spec (baseProduct i)).1
  exact le_antisymm (next_le hu (clear_primorial (threshold_coprime_place i)))
    (threshold_spec i).2

private theorem firstStart_eq_threshold (i : ℕ) : firstStart i = threshold i := by
  have hmem : next (firstStart i) = baseProduct i :=
    Nat.sInf_mem (s := {x : ℕ | next x = baseProduct i}) ⟨threshold i, next_threshold i⟩
  have hpos : 0 < firstStart i := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, next_zero] at hmem
    exact (primorial_pos i).ne hmem
  exact le_antisymm
    (Nat.sInf_le (s := {x : ℕ | next x = baseProduct i}) (next_threshold i))
    (threshold_le hpos hmem.ge)

/-- Each primorial after 2 yields a gap at least as large as the previous primorial. -/
private theorem primorial_le_next_gap (j : ℕ) (hj : 0 < j) :
    baseProduct j ≤ a (j + 1) := by
  have hbound : threshold (j + 1) ≤ baseProduct (j + 1) - baseProduct j := by
    obtain ⟨u, hdu, hu, huu⟩ := exists_multiple_in_interval (p_pos j) (primorial_pos j)
    have htu : threshold (j + 1) ≤ u :=
      threshold_le_of_forbidden j.le_succ hu (fun k hjk hk => by
        have : k = j := by omega
        simpa [this] using hdu)
    by_cases hj1 : j = 1
    · have ht : threshold (1 + 1) ≤ 3 :=
        threshold_le_of_forbidden (j := 1) (by omega)
          (by rw [primorial_one]; omega) (fun k hk hk' => by
            have : k = 1 := by omega
            simp [this, p_one])
      rw [hj1, primorial_succ, primorial_one, p_one]
      simpa using (ht.trans (by decide : 3 ≤ 2 * 3 - 2))
    · have hj2 : 2 ≤ j := by omega
      have hpj : 5 ≤ p j := p_two ▸ p_mono.monotone hj2
      have hPj : 2 ≤ baseProduct j := primorial_one ▸
        primorial_mono.monotone (show 1 ≤ j by omega)
      have hmul : p j ≤ baseProduct j * (p j - 2) := by
        calc
          p j ≤ 2 * (p j - 2) := by omega
          _ ≤ baseProduct j * (p j - 2) := Nat.mul_le_mul_right _ hPj
      have heq : baseProduct j * (p j - 2) + (baseProduct j + baseProduct j) =
          baseProduct (j + 1) := by
        rw [primorial_succ, ← Nat.mul_two, ← Nat.mul_add,
          show p j - 2 + 2 = p j by omega]
      omega
  rw [a, firstStart_eq_threshold]
  have hlt : baseProduct j < baseProduct (j + 1) := primorial_mono j.lt_succ_self
  omega

private theorem gap_threshold (i : ℕ) : gap (threshold i) = a i := by
  rw [gap, next_threshold, a, firstStart_eq_threshold]

private theorem gap_zero : gap 0 = 0 := by simp [gap, next_zero]

private theorem threshold_one : threshold 1 = 2 := by
  have hup : threshold 1 ≤ 2 :=
    threshold_le (by decide) (by rw [primorial_one]; exact (next_spec 2).1)
  have hp := (threshold_spec 1).1
  have hn := (threshold_spec 1).2
  by_contra h
  have h1 : threshold 1 = 1 := by omega
  have hc : Clear 1 1 := fun i hi =>
    ((show ¬ p i ≤ 1 by have := p_ge i; omega) (Nat.le_of_dvd (by decide) hi)).elim
  have hl := next_le (le_refl 1) hc
  rw [h1, primorial_one] at hn
  omega

private theorem a_one : a 1 = 0 := by
  rw [a, firstStart_eq_threshold, primorial_one, threshold_one]

private theorem a_lt_primorial (i : ℕ) : a i < baseProduct i := by
  rw [a, firstStart_eq_threshold]
  have hp := primorial_pos i
  have ht := (threshold_spec i).1
  omega

private theorem threshold_beyond_one_is_record (j : ℕ) (hj : 0 < j) :
    IsRecord (threshold (j + 1)) := by
  have hprev : ∀ x < threshold (j + 1), gap x < baseProduct j := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · rw [gap_zero]
        exact primorial_pos _
      by_cases hrec : IsRecord x
      · obtain ⟨i, hi⟩ := record_ends_at_primorial hxpos hrec
        have hlt : baseProduct i < baseProduct (j + 1) := by
          by_contra! hn
          exact (not_le_of_gt hx) (threshold_le hxpos (hi ▸ hn))
        have hij : i ≤ j := Nat.le_of_lt_succ (primorial_mono.lt_iff_lt.mp hlt)
        rw [gap, hi]
        have hle := primorial_mono.monotone hij
        have hp := primorial_pos j
        omega
      · unfold IsRecord at hrec
        push Not at hrec
        obtain ⟨z, hzx, hzg⟩ := hrec
        exact hzg.trans_lt (ih z hzx (hzx.trans hx))
  intro x hx
  rw [gap_threshold]
  exact (hprev x hx).trans_le (primorial_le_next_gap j hj)

theorem result :
    StrictMono (fun i : ℕ => a (i + 1)) ∧
      Set.range (fun i : ℕ => a (i + 1)) =
        {v : ℕ | ∃ x : ℕ, gap x = v ∧ ∀ z < x, gap z < gap x} := by
  refine ⟨strictMono_nat_of_lt_succ ?_, Set.ext ?_⟩
  · intro i
    exact (a_lt_primorial (i + 1)).trans_le (primorial_le_next_gap (i + 1) (by omega))
  · intro v
    constructor
    · rintro ⟨i, rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact ⟨0, gap_zero.trans a_one.symm, fun z hz => (Nat.not_lt_zero z hz).elim⟩
      · exact ⟨threshold (i + 1), gap_threshold _, threshold_beyond_one_is_record i hi⟩
    · rintro ⟨x, hxv, hrec⟩
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · exact ⟨0, a_one.trans (gap_zero.symm.trans hxv)⟩
      obtain ⟨i, hi⟩ := record_ends_at_primorial hx hrec
      have hip : 0 < i := by
        by_contra! hn
        have h0 := hrec 0 hx
        rw [gap_zero, gap, hi, Nat.eq_zero_of_le_zero hn, primorial_zero] at h0
        omega
      have hle : threshold i ≤ x := threshold_le hx hi.ge
      have heq : threshold i = x := by
        by_contra hn
        have ht := hrec _ (lt_of_le_of_ne hle hn)
        rw [gap_threshold, a, firstStart_eq_threshold, gap, hi] at ht
        omega
      refine ⟨i - 1, ?_⟩
      change a (i - 1 + 1) = v
      rw [show i - 1 + 1 = i by omega, ← gap_threshold, heq, hxv]

end OMA.P_oeis_a358214

theorem OMA.solution : type_of% @OMA.S_oeis_a358214.main := by
  exact OMA.P_oeis_a358214.result
