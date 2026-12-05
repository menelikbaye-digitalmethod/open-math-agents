import OMAStatements.S_oeis_a117339
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Range

-- Reduction oeis-a117339.R3 of A117339: a(n) = a(n-1) + a(n-2); if a(n) is not prime divide a(n) by its largest prime factor.
-- Credit: @fstyou
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a117339_R3

open OMA.S_oeis_a117339

/-- Sizes at relatively large divisor events on even sums are bounded. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → ∃ B, ∀ i : ℕ,
    let s := term a b i + term a b (i + 1)
    let q := if s.Prime then 1 else s.primeFactorsList.getLastD 1
    2 ∣ s → s ≤ 2 * ((3220 ^ (200000 : ℕ)) ^ 2 * (8050 * (q ^ 200000) ^ 3)) → s ≤ B

/-- Sizes at relatively large divisor events on odd sums are bounded. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → ∃ B, ∀ i : ℕ,
    let s := term a b i + term a b (i + 1)
    let q := if s.Prime then 1 else s.primeFactorsList.getLastD 1
    (¬ 2 ∣ s) → s ≤ 2 * ((3220 ^ (200000 : ℕ)) ^ 2 * (8050 * (q ^ 200000) ^ 3)) → s ≤ B

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117339.main := by
  let weight (i j : Fin 6) : ℕ × ℕ :=
    ([(1, 2), (1310, 331), (1, 2), (1, 2), (1, 2), (1310, 331),
      (442, 1323), (330, 264), (263, 1020), (225, 1349), (263, 1610), (330, 444),
      (1, 2), (1336, 226), (1, 2), (1012, 1452), (1, 2), (1336, 668),
      (1, 2), (1437, 594), (1336, 1349), (1, 2), (1336, 1349), (1437, 594),
      (1, 2), (1336, 668), (1, 2), (1012, 1452), (1, 2), (1336, 226),
      (442, 1323), (330, 444), (263, 1610), (225, 1349), (263, 1020), (330, 264)] :
        List (ℕ × ℕ))[6 * i.val + j.val]!

  let res (n : ℕ) : Fin 6 := ⟨n % 6, by omega⟩

  let score (a b : ℕ) : ℕ :=
    let w := weight (res a) (res b)
    max (w.1 * a) (w.2 * b)

  have limits : ∀ i j : Fin 6,
      let w := weight i j
      0 < w.1 ∧ 0 < w.2 ∧ w.1 ≤ 1610 ∧ w.2 ≤ 1610 := by decide

  let fits (v w : ℕ × ℕ) (d : ℕ) : Prop :=
    10000 * w.1 ≤ 9997 * v.2 ∧ 10000 * w.2 * (v.1 + v.2) ≤ 9997 * d * v.1 * v.2

  letI : ∀ (v w : ℕ × ℕ) (d : ℕ), Decidable (fits v w d) := fun v w d => by
    unfold fits
    infer_instance

  have table : ∀ i j t : Fin 6,
      let s := (i.val + j.val) % 6
      (s = t.val ∧ (t.val = 1 ∨ t.val = 5) → fits (weight i j) (weight j t) 1) ∧
      (s = t.val → fits (weight i j) (weight j t) 7) ∧
      ((s + t.val) % 6 = 0 → fits (weight i j) (weight j t) 11) := by decide

  have box {v w : ℕ × ℕ} {a b c d : ℕ}
      (hv₁ : 0 < v.1) (hv₂ : 0 < v.2) (hd : 0 < d)
      (hfit : fits v w d) (hc : d * c ≤ a + b) :
      10000 * max (w.1 * b) (w.2 * c) ≤ 9997 * max (v.1 * a) (v.2 * b) := by
    let m := max (v.1 * a) (v.2 * b)
    have h₁ : v.1 * a ≤ m := le_max_left _ _
    have h₂ : v.2 * b ≤ m := le_max_right _ _
    have hb : 10000 * (w.1 * b) ≤ 9997 * m := calc
      _ = (10000 * w.1) * b := by ring1
      _ ≤ (9997 * v.2) * b := Nat.mul_le_mul_right b hfit.1
      _ = 9997 * (v.2 * b) := by ring1
      _ ≤ _ := Nat.mul_le_mul_left _ h₂
    have hscale : 0 < d * (v.1 * v.2) := Nat.mul_pos hd (Nat.mul_pos hv₁ hv₂)
    have hcp : d * (v.1 * v.2) * (10000 * (w.2 * c)) ≤
        d * (v.1 * v.2) * (9997 * m) := calc
      _ = 10000 * w.2 * (v.1 * v.2) * (d * c) := by ring1
      _ ≤ 10000 * w.2 * (v.1 * v.2) * (a + b) := Nat.mul_le_mul_left _ hc
      _ = 10000 * w.2 * (v.2 * (v.1 * a) + v.1 * (v.2 * b)) := by ring1
      _ ≤ 10000 * w.2 * (v.2 * m + v.1 * m) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂))
      _ = (10000 * w.2 * (v.1 + v.2)) * m := by ring1
      _ ≤ (9997 * d * v.1 * v.2) * m := Nat.mul_le_mul_right m hfit.2
      _ = _ := by ring1
    have hcb : 10000 * (w.2 * c) ≤ 9997 * m := Nat.le_of_mul_le_mul_left hcp hscale
    rcases le_total (w.1 * b) (w.2 * c) with h | h
    · simpa only [max_eq_right h] using hcb
    · simpa only [max_eq_left h] using hb

  have primeRes (p : ℕ) (hp : p.Prime) (h : 5 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
    have nd2 : ¬ 2 ∣ p := fun hd => by rcases (Nat.dvd_prime hp).mp hd with h' | h' <;> omega
    have nd3 : ¬ 3 ∣ p := fun hd => by rcases (Nat.dvd_prime hp).mp hd with h' | h' <;> omega
    omega

  have contraction {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
      (rough : ∃ p ∈ (a + b).primeFactorsList, 5 < p) :
      0 < reduceSum (a + b) ∧ 10000 * score b (reduceSum (a + b)) ≤ 9997 * score a b := by
    obtain ⟨p, hp, big⟩ := rough
    let n := a + b
    have hn : 5 < n := lt_of_lt_of_le big
      (Nat.le_of_dvd (by dsimp [n]; omega) (Nat.dvd_of_mem_primeFactorsList hp))
    let i := res a
    let j := res b
    have v := limits i j
    have sumres : (i.val + j.val) % 6 = n % 6 := (Nat.add_mod a b 6).symm
    by_cases prime : n.Prime
    · have eq : reduceSum (a + b) = n := if_pos prime
      rw [eq]
      exact ⟨by omega, box v.1 v.2.1 (by decide) ((table i j (res n)).1 ⟨sumres, primeRes n prime hn⟩)
        (by simp [n])⟩
    · have ne := (Nat.primeFactorsList_ne_nil n).mpr (by omega)
      let q := n.primeFactorsList.getLast ne
      have mem : q ∈ n.primeFactorsList := List.getLast_mem ne
      have pq := Nat.prime_of_mem_primeFactorsList mem
      have hle : p ≤ q := (List.isChain_iff_pairwise.mp (Nat.isChain_primeFactorsList n)).rel_getLast hp
      have qr := primeRes q pq (by omega)
      let c := n / q
      have hd := Nat.dvd_of_mem_primeFactorsList mem
      have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd (by omega) hd) pq.pos
      have exactProd : c * q = n := Nat.div_mul_cancel hd
      have lastD (l : List ℕ) (h : l ≠ []) : l.getLastD 1 = l.getLast h := by
        cases l <;> first | contradiction | rfl
      have eq : reduceSum (a + b) = c := by
        change (if n.Prime then n else n / n.primeFactorsList.getLastD 1) = n / n.primeFactorsList.getLast ne
        rw [if_neg prime, lastD _ ne]
      rw [eq]
      refine ⟨hc, ?_⟩
      have rem : (c % 6 * (q % 6)) % 6 = n % 6 := by rw [← Nat.mul_mod, exactProd]
      rcases qr with h | h
      · have qmin : 7 ≤ q := by omega
        have edge : (i.val + j.val) % 6 = (res c).val := by
          change (i.val + j.val) % 6 = c % 6
          rw [h] at rem
          omega
        apply box v.1 v.2.1 (by decide) ((table i j (res c)).2.1 edge)
        calc
          7 * c = c * 7 := Nat.mul_comm _ _
          _ ≤ c * q := Nat.mul_le_mul_left c qmin
          _ = a + b := exactProd
      · have qmin : 11 ≤ q := by omega
        have edge : ((i.val + j.val) % 6 + (res c).val) % 6 = 0 := by
          change ((i.val + j.val) % 6 + c % 6) % 6 = 0
          rw [h] at rem
          omega
        apply box v.1 v.2.1 (by decide) ((table i j (res c)).2.2 edge)
        calc
          11 * c = c * 11 := Nat.mul_comm _ _
          _ ≤ c * q := Nat.mul_le_mul_left c qmin
          _ = a + b := exactProd

  have shift (a b i n : ℕ) :
      term (term a b i) (term a b (i + 1)) n = term a b (i + n) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [term]
    | one => rfl
    | more n h₀ h₁ =>
      change reduceSum (_ + _) = reduceSum (_ + _)
      rw [h₀, h₁]
      simp [Nat.add_assoc]

  have score_le (a b : ℕ) : score a b ≤ 1610 * max a b := by
    have h := limits (res a) (res b)
    exact max_le (Nat.mul_le_mul h.2.2.1 (le_max_left _ _))
      (Nat.mul_le_mul h.2.2.2 (le_max_right _ _))

  have score_ge (a b : ℕ) : max a b ≤ score a b := by
    let w := weight (res a) (res b)
    have hl := limits (res a) (res b)
    change max a b ≤ max (w.1 * a) (w.2 * b)
    exact max_le_max
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right a (Nat.succ_le_of_lt hl.1))
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right b (Nat.succ_le_of_lt hl.2.1))

  let stepDivisor (s : ℕ) : ℕ :=
    if s.Prime then 1 else s.primeFactorsList.getLastD 1

  have divisor_spec {s : ℕ} (hs : 2 ≤ s) :
      0 < stepDivisor s ∧ stepDivisor s * reduceSum s = s := by
    by_cases hp : s.Prime
    · simp [stepDivisor, reduceSum, hp]
    have hne := (Nat.primeFactorsList_ne_nil s).mpr (by omega)
    have lastD (l : List ℕ) (h : l ≠ []) : l.getLastD 1 = l.getLast h := by
      cases l <;> first | contradiction | rfl
    simp only [stepDivisor, reduceSum, if_neg hp, lastD _ hne]
    have hm := List.getLast_mem hne
    exact ⟨(Nat.prime_of_mem_primeFactorsList hm).pos,
      Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactorsList hm)⟩

  have positive_term (a b i : ℕ) (ha : 0 < a) (hb : 0 < b) : 0 < term a b i := by
    induction i using Nat.twoStepInduction with
    | zero => exact ha
    | one => exact hb
    | more i h₀ h₁ =>
      have h := (divisor_spec (by omega : 2 ≤ term a b i + term a b (i + 1))).2
      change 0 < reduceSum (term a b i + term a b (i + 1))
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn, Nat.mul_zero] at h
      omega

  have coprime_pair (a b i : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
      (term a b i).Coprime (term a b (i + 1)) := by
    induction i with
    | zero => exact hc
    | succ i ih =>
      let x := term a b i
      let y := term a b (i + 1)
      have h := (divisor_spec (s := x + y) (by
        have hx := positive_term a b i ha hb
        have hy := positive_term a b (i + 1) ha hb
        dsimp [x, y]
        omega)).2
      have hy : y.Coprime (x + y) := Nat.coprime_add_self_right.mpr ih.symm
      change y.Coprime (reduceSum (x + y))
      exact Nat.Coprime.coprime_dvd_right ⟨stepDivisor (x + y), by rw [Nat.mul_comm]; exact h.symm⟩ hy

  have pair_coefficients (t d : ℕ → ℕ) (Q n : ℕ) (hQ : 2 ≤ Q)
      (step : ∀ i, d i * t (i + 2) = t i + t (i + 1))
      (bound : ∀ i < n, 0 < d i ∧ d i ≤ Q) :
      ∃ D A B C E : ℕ, A + B ≤ Q ^ n ∧ C + E ≤ Q ^ n ∧ 0 < E ∧
        D * t n = A * t 0 + B * t 1 ∧ D * t (n + 1) = C * t 0 + E * t 1 := by
    induction n with
    | zero => exact ⟨1, 1, 0, 0, 1, by simp, by simp, by decide, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨D, A, B, C, E, hab, hce, he, hu, hv⟩ := ih fun i hi => bound i (by omega)
      obtain ⟨hd, hdq⟩ := bound n (by omega)
      refine ⟨d n * D, d n * C, d n * E, A + C, B + E, ?_, ?_, by omega, ?_, ?_⟩
      · rw [← Nat.mul_add, pow_succ, Nat.mul_comm (Q ^ n) Q]
        exact Nat.mul_le_mul hdq hce
      · have hmul := Nat.mul_le_mul_right (Q ^ n) hQ
        rw [pow_succ, Nat.mul_comm (Q ^ n) Q]
        omega
      · calc
          (d n * D) * t (n + 1) = d n * (D * t (n + 1)) := by rw [Nat.mul_assoc]
          _ = d n * C * t 0 + d n * E * t 1 := by rw [hv]; ring1
      · calc
          (d n * D) * t (n + 2) = D * (d n * t (n + 2)) := by ac_rfl
          _ = (A + C) * t 0 + (B + E) * t 1 := by
            rw [step n, Nat.mul_add, hu, hv]
            ring1

  have common_divisor_bound (a b i n Q v : ℕ) (ha : 0 < a) (hb : 0 < b)
      (hc : a.Coprime b) (hQ : 2 ≤ Q)
      (bound : ∀ j < n, stepDivisor (term a b (i + j) + term a b (i + j + 1)) ≤ Q)
      (hx : v ∣ term a b i) (hy : v ∣ term a b (i + n + 1)) :
      v ≤ Q ^ n := by
    let t (j : ℕ) := term a b (i + j)
    let d (j : ℕ) := stepDivisor (t j + t (j + 1))
    have exact_update (j : ℕ) : 0 < d j ∧ d j * t (j + 2) = t j + t (j + 1) := by
      have h₀ := positive_term a b (i + j) ha hb
      have h₁ := positive_term a b (i + j + 1) ha hb
      have h := divisor_spec (s := t j + t (j + 1)) (by dsimp [t]; rw [← Nat.add_assoc]; omega)
      have hterm : t (j + 2) = reduceSum (t j + t (j + 1)) := by
        simp only [t, ← Nat.add_assoc]
        rfl
      rw [hterm]
      exact h
    obtain ⟨D, _, _, C, E, _, heq, he, _, hlast⟩ := pair_coefficients t d Q n hQ
      (fun j => (exact_update j).2) (fun j hj => ⟨(exact_update j).1, by
        simpa only [d, t, ← Nat.add_assoc] using bound j hj⟩)
    have cop : v.Coprime (t 1) := Nat.Coprime.coprime_dvd_left hx (coprime_pair a b i ha hb hc)
    have hx' : v ∣ C * t 0 := dvd_mul_of_dvd_right hx C
    have hy' : v ∣ D * t (n + 1) := dvd_mul_of_dvd_right (by simpa only [t, ← Nat.add_assoc] using hy) D
    rw [hlast] at hy'
    have hE := cop.dvd_of_dvd_mul_right ((Nat.dvd_add_iff_right hx').mpr hy')
    exact (Nat.le_of_dvd he hE).trans (by omega)

  let smooth (s : ℕ) : Prop := ∀ p ∈ s.primeFactorsList, p ≤ 5

  letI : ∀ s : ℕ, Decidable (smooth s) := fun s => by
    unfold smooth
    infer_instance

  let count (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℕ :=
    ((Finset.range n).filter P).card

  have count_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
      count P (n + 1) = count P n + if P n then 1 else 0 := by
    unfold count
    rw [Finset.range_add_one, Finset.filter_insert]
    split <;> rename_i h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

  have add_counts (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
      count P n + count (fun i => ¬ P i) n = n := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      rw [count_succ, count_succ]
      by_cases h : P n <;> simp [h] <;> omega

  have product_bound (H : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] (m : ℕ)
      (step_smooth : ∀ i < m, P i → H (i + 1) ≤ 3220 * H i)
      (step_rough : ∀ i < m, ¬ P i → 10000 * H (i + 1) ≤ 9997 * H i) :
      10000 ^ count (fun i => ¬ P i) m * H m ≤
        9997 ^ count (fun i => ¬ P i) m * 3220 ^ count P m * H 0 := by
    induction m with
    | zero => simp [count]
    | succ m ih =>
      have old := ih (fun i hi => step_smooth i (by omega)) (fun i hi => step_rough i (by omega))
      let r := count (fun i => ¬ P i) m
      let c := count P m
      change 10000 ^ r * H m ≤ 9997 ^ r * 3220 ^ c * H 0 at old
      by_cases h : P m
      · simp only [count_succ, h, not_true_eq_false, if_false, if_true, Nat.add_zero]
        change 10000 ^ r * H (m + 1) ≤ 9997 ^ r * 3220 ^ (c + 1) * H 0
        calc
          _ ≤ 3220 * (10000 ^ r * H m) := by
            have hs := Nat.mul_le_mul_left (10000 ^ r) (step_smooth m (by omega) h)
            simpa only [Nat.mul_left_comm] using hs
          _ ≤ 3220 * (9997 ^ r * 3220 ^ c * H 0) := Nat.mul_le_mul_left _ old
          _ = _ := by rw [pow_succ]; ac_rfl
      · simp only [count_succ, h, not_false_eq_true, if_true, if_false, Nat.add_zero]
        change 10000 ^ (r + 1) * H (m + 1) ≤ 9997 ^ (r + 1) * 3220 ^ c * H 0
        rw [pow_succ, pow_succ]
        calc
          _ = 10000 ^ r * (10000 * H (m + 1)) := by ac_rfl
          _ ≤ 10000 ^ r * (9997 * H m) := Nat.mul_le_mul_left _ (step_rough m (by omega) h)
          _ = 9997 * (10000 ^ r * H m) := by ac_rfl
          _ ≤ 9997 * (9997 ^ r * 3220 ^ c * H 0) := Nat.mul_le_mul_left _ old
          _ = _ := by ac_rfl

  have bernoulli (n : ℕ) : (9997 + 3 * n) * 9997 ^ n ≤ 9997 * 10000 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : (9997 + 3 * (n + 1)) * 9997 ≤ 10000 * (9997 + 3 * n) := by omega
      rw [pow_succ, pow_succ]
      calc
        _ = ((9997 + 3 * (n + 1)) * 9997) * 9997 ^ n := by ac_rfl
        _ ≤ (10000 * (9997 + 3 * n)) * 9997 ^ n := Nat.mul_le_mul_right _ h
        _ = 10000 * ((9997 + 3 * n) * 9997 ^ n) := by ac_rfl
        _ ≤ 10000 * (9997 * 10000 ^ n) := Nat.mul_le_mul_left _ ih
        _ = _ := by ac_rfl

  have lift_power (n : ℕ) (h : 4 * 9997 ^ n ≤ 10000 ^ n) :
      4 ^ 19 * 9997 ^ (n * 19) ≤ 10000 ^ (n * 19) := by
    simpa only [Nat.mul_pow, pow_mul] using Nat.pow_le_pow_left h 19

  have extend_power (r k : ℕ) (h : 4 ^ 19 * 9997 ^ r ≤ 10000 ^ r) :
      4 ^ 19 * 9997 ^ (r + k) ≤ 10000 ^ (r + k) := by
    simp only [pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide : 9997 ≤ 10000) k)

  have rough_power (r : ℕ) (hr : 190000 ≤ r) :
      4 ^ 19 * 9997 ^ r ≤ 10000 ^ r := by
    have low : 4 * 9997 ^ (10000 : ℕ) ≤ 10000 ^ (10000 : ℕ) := by
      apply Nat.le_of_mul_le_mul_left (c := 9997) _ (by decide)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (by decide : 9997 * 4 ≤ 9997 + 3 * 10000)).trans (bernoulli 10000)
    have h := lift_power 10000 low
    rw [show 10000 * 19 = 190000 by decide] at h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    exact extend_power 190000 k h

  have sparse_block (H : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
      (few : count P 200000 ≤ 3)
      (step_smooth : ∀ i < 200000, P i → H (i + 1) ≤ 3220 * H i)
      (step_rough : ∀ i < 200000, ¬ P i → 10000 * H (i + 1) ≤ 9997 * H i) :
      H 200000 ≤ H 0 := by
    let r := count (fun i => ¬ P i) 200000
    have hr : 190000 ≤ r := by
      have h := add_counts P 200000
      dsimp [r]
      omega
    have smallPow : 3220 ^ count P 200000 ≤ 4 ^ 19 :=
      (Nat.pow_le_pow_right (by decide : 0 < 3220) few).trans (by decide)
    apply Nat.le_of_mul_le_mul_left (c := 10000 ^ r) _ (Nat.pow_pos (by decide))
    calc
      _ ≤ 9997 ^ r * 3220 ^ count P 200000 * H 0 := product_bound H P _ step_smooth step_rough
      _ ≤ (9997 ^ r * 4 ^ 19) * H 0 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ smallPow)
      _ ≤ _ := Nat.mul_le_mul_right _ (by rw [Nat.mul_comm]; exact rough_power r hr)

  have list_decompose (xs : List ℕ) (h : ∀ p ∈ xs, p = 2 ∨ p = 3 ∨ p = 5) :
      ∃ i j k : ℕ, xs.prod = 2 ^ i * 3 ^ j * 5 ^ k := by
    induction xs with
    | nil => exact ⟨0, 0, 0, by simp⟩
    | cons p xs ih =>
      obtain ⟨i, j, k, hs⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      rcases h p List.mem_cons_self with rfl | rfl | rfl
      · exact ⟨i + 1, j, k, by rw [List.prod_cons, hs, pow_succ]; ac_rfl⟩
      · exact ⟨i, j + 1, k, by rw [List.prod_cons, hs, pow_succ]; ac_rfl⟩
      · exact ⟨i, j, k + 1, by rw [List.prod_cons, hs, pow_succ]; ac_rfl⟩

  let primeAt (p : Fin 3) : ℕ := if p = 0 then 2 else if p = 1 then 3 else 5

  have prime_power (s z R : ℕ) (hs0 : s ≠ 0) (hs : smooth s) (hz : 0 < z) (hdiv : z ∣ s)
      (hlarge : R ^ 3 < z) : ∃ p : Fin 3, ∃ e, R < primeAt p ^ e ∧ primeAt p ^ e ∣ z := by
    have hf (p : ℕ) (hp : p ∈ z.primeFactorsList) : p = 2 ∨ p = 3 ∨ p = 5 := by
      have hpr := Nat.prime_of_mem_primeFactorsList hp
      have hh := hs p ((Nat.mem_primeFactorsList hs0).mpr
        ⟨hpr, (Nat.dvd_of_mem_primeFactorsList hp).trans hdiv⟩)
      have h₂ := hpr.two_le
      have h₄ : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hpr)
      omega
    obtain ⟨i, j, k, he⟩ := list_decompose z.primeFactorsList hf
    rw [Nat.prod_primeFactorsList hz.ne'] at he
    by_cases h₂ : R < 2 ^ i
    · exact ⟨0, i, by simpa [primeAt] using h₂, (by
        rw [he]
        simp [primeAt, Nat.mul_assoc])⟩
    by_cases h₃ : R < 3 ^ j
    · refine ⟨1, j, by simpa [primeAt] using h₃, ?_⟩
      rw [he]
      simpa [primeAt] using Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left (3 ^ j) (2 ^ i)) (5 ^ k)
    by_cases h₅ : R < 5 ^ k
    · exact ⟨2, k, by simpa [primeAt] using h₅, by rw [he]; simp [primeAt]⟩
    exfalso
    apply (not_le_of_gt hlarge)
    rw [he, pow_succ, pow_succ, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

  have divisor_small (s : ℕ) (h₂ : 2 ≤ s) (hs : smooth s) : stepDivisor s ≤ 5 := by
    by_cases hp : s.Prime
    · simp [stepDivisor, hp]
    have hne := (Nat.primeFactorsList_ne_nil s).mpr (by omega)
    have lastD (l : List ℕ) (h : l ≠ []) : l.getLastD 1 = l.getLast h := by
      cases l <;> first | contradiction | rfl
    simp only [stepDivisor, if_neg hp, lastD _ hne]
    exact hs _ (List.getLast_mem hne)

  have pos_divide (s z d : ℕ) (hd : 0 < d) (he : d * z = s) : z ≤ s := by
    rw [← he]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right z (Nat.succ_le_of_lt hd)

  have step_score (a b i : ℕ) (ha : 0 < a) (hb : 0 < b) :
      score (term a b (i + 1)) (term a b (i + 2)) ≤ 3220 * score (term a b i) (term a b (i + 1)) := by
    let x := term a b i
    let y := term a b (i + 1)
    let z := reduceSum (x + y)
    have hx : 0 < x := positive_term a b i ha hb
    have hy : 0 < y := positive_term a b (i + 1) ha hb
    obtain ⟨hd, he⟩ := divisor_spec (s := x + y) (by omega)
    have hz : z ≤ x + y := pos_divide _ _ _ hd he
    change score y z ≤ 3220 * score x y
    calc
      _ ≤ 1610 * max y z := score_le _ _
      _ ≤ 1610 * (x + y) := Nat.mul_le_mul_left _ (max_le (by omega) hz)
      _ ≤ 3220 * score x y := by
        have hx := (le_max_left x y).trans (score_ge x y)
        have hy := (le_max_right x y).trans (score_ge x y)
        omega

  let height (a b i : ℕ) : ℕ := score (term a b i) (term a b (i + 1))

  have smooth_output_power (a b i R : ℕ) (ha : 0 < a) (hb : 0 < b)
      (h : smooth (term a b i + term a b (i + 1))) (hH : 8050 * R ^ 3 < height a b i) :
      ∃ p : Fin 3, ∃ e, R < primeAt p ^ e ∧ primeAt p ^ e ∣ term a b (i + 2) := by
    let x := term a b i
    let y := term a b (i + 1)
    let z := term a b (i + 2)
    let s := x + y
    have hs : 2 ≤ s := by
      have hx : 0 < x := positive_term a b i ha hb
      have hy : 0 < y := positive_term a b (i + 1) ha hb
      dsimp [s]
      omega
    have he : stepDivisor s * z = s := (divisor_spec hs).2
    have hsz : s ≤ 5 * z := he ▸ Nat.mul_le_mul_right z (divisor_small s hs h)
    have hz : R ^ 3 < z := by
      change 8050 * R ^ 3 < score x y at hH
      have hh := (score_le x y).trans (Nat.mul_le_mul_left 1610 (max_le (by dsimp [s]; omega) (by dsimp [s]; omega) : max x y ≤ s))
      omega
    exact prime_power s z R (by omega) h (positive_term a b (i + 2) ha hb)
      ⟨stepDivisor s, by rw [Nat.mul_comm]; exact he.symm⟩ hz

  have high_block_sparse (a b start Q L : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
      (hQ : 2 ≤ Q)
      (divisors : ∀ i < L, stepDivisor (term a b (start + i) + term a b (start + i + 1)) ≤ Q)
      (high : ∀ i < L, 8050 * (Q ^ L) ^ 3 < height a b (start + i)) :
      count (fun i => smooth (term a b (start + i) + term a b (start + i + 1))) L ≤ 3 := by
    classical
    let S (i : ℕ) := smooth (term a b (start + i) + term a b (start + i + 1))
    let T := (Finset.range L).filter S
    have input (i : T) : (i : ℕ) < L ∧ S i := by
      simpa only [T, Finset.mem_filter, Finset.mem_range] using i.property
    have data (i : T) : ∃ p : Fin 3, ∃ e, Q ^ L < primeAt p ^ e ∧
        primeAt p ^ e ∣ term a b (start + (i : ℕ) + 2) :=
      smooth_output_power a b _ _ ha hb (input i).2 (high _ (input i).1)
    let color (i : T) := Classical.choose (data i)
    have clash {i j : T} (hij : (i : ℕ) < (j : ℕ)) (hcij : color i = color j) : False := by
      obtain ⟨ei, hi, hdi⟩ := Classical.choose_spec (data i)
      obtain ⟨ej, hj, hdj⟩ := Classical.choose_spec (data j)
      change Q ^ L < primeAt (color j) ^ ej at hj
      change primeAt (color j) ^ ej ∣ term a b (start + (j : ℕ) + 2) at hdj
      rw [← hcij] at hj hdj
      let v := primeAt (color i) ^ min ei ej
      have hvi : v ∣ term a b (start + (i : ℕ) + 2) := (pow_dvd_pow _ (min_le_left _ _)).trans hdi
      have hvj : v ∣ term a b (start + (j : ℕ) + 2) := (pow_dvd_pow _ (min_le_right _ _)).trans hdj
      have hv : Q ^ L < v := by
        rcases le_total ei ej with h | h
        · simpa [v, min_eq_left h] using hi
        · simpa [v, min_eq_right h] using hj
      let n := (j : ℕ) - (i : ℕ) - 1
      have hlast : start + (i : ℕ) + 2 + n + 1 = start + (j : ℕ) + 2 := by dsimp [n]; omega
      have hn : n ≤ L := by have := (input j).1; dsimp [n]; omega
      have hstep (m : ℕ) (hm : m < n) :
          stepDivisor (term a b (start + (i : ℕ) + 2 + m) +
              term a b (start + (i : ℕ) + 2 + m + 1)) ≤ Q := by
        have hpos : (i : ℕ) + 2 + m < L := by have := (input j).1; dsimp [n] at hm; omega
        simpa only [Nat.add_assoc] using divisors ((i : ℕ) + 2 + m) hpos
      have hvQ := common_divisor_bound a b (start + (i : ℕ) + 2) n Q v ha hb hc hQ hstep hvi (hlast.symm ▸ hvj)
      exact hv.not_ge (hvQ.trans (Nat.pow_le_pow_right (by omega) hn))
    have inj : Function.Injective color := by
      intro i j he
      by_contra hn
      rcases lt_or_gt_of_ne (Subtype.val_injective.ne hn) with h | h
      · exact clash h he
      · exact clash h he.symm
    have hcard := Fintype.card_le_of_injective color inj
    change T.card ≤ 3
    simpa only [Fintype.card_coe, Fintype.card_fin] using hcard

  let EventuallyPeriodic (a b : ℕ) : Prop :=
    ∃ s d : ℕ, 0 < d ∧ ∀ n ≥ s, term a b (n + d) = term a b n

  have periodic_of_pair (a b i j : ℕ) (hij : i < j)
      (h : (term a b i, term a b (i + 1)) = (term a b j, term a b (j + 1))) : EventuallyPeriodic a b := by
    refine ⟨i, j - i, by omega, ?_⟩
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have he : i + k + (j - i) = j + k := by omega
    have h₀ : term a b i = term a b j := congrArg Prod.fst h
    have h₁ : term a b (i + 1) = term a b (j + 1) := congrArg Prod.snd h
    rw [he, ← shift a b j k, ← shift a b i k, h₀, h₁]

  have eventually_high (a b B : ℕ) (hn : ¬ EventuallyPeriodic a b) :
      ∃ N, ∀ i ≥ N, B < height a b i := by
    by_contra absent
    have lows (j : ℕ) : ∃ i ≥ j, height a b i ≤ B := by
      by_contra h
      apply absent
      exact ⟨j, fun i hi => lt_of_not_ge (fun hB => h ⟨i, hi, hB⟩)⟩
    let pick (j : ℕ) := Classical.choose (lows j)
    have hp (j : ℕ) : j ≤ pick j ∧ height a b (pick j) ≤ B := Classical.choose_spec (lows j)
    let idx : ℕ → ℕ := fun k => Nat.rec (pick 0) (fun _ u => pick (u + 1)) k
    have hlt (k : ℕ) : idx k < idx (k + 1) := (hp (idx k + 1)).1
    have hi : StrictMono idx := strictMono_nat_of_lt_succ hlt
    have hB (k : ℕ) : height a b (idx k) ≤ B := by
      cases k with
      | zero => exact (hp 0).2
      | succ k => exact (hp (idx k + 1)).2
    let boundedPair (k : ℕ) : Fin (B + 1) × Fin (B + 1) :=
      let x := term a b (idx k)
      let y := term a b (idx k + 1)
      have hxy : max x y ≤ B := (score_ge x y).trans (hB k)
      (⟨x, by have := (le_max_left x y).trans hxy; omega⟩,
        ⟨y, by have := (le_max_right x y).trans hxy; omega⟩)
    obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite boundedPair
    have eq : (term a b (idx m), term a b (idx m + 1)) = (term a b (idx n), term a b (idx n + 1)) :=
      congrArg (fun p : Fin (B + 1) × Fin (B + 1) => (p.1.val, p.2.val)) he
    exact hn (by
      rcases lt_or_gt_of_ne hne with h | h
      · exact periodic_of_pair a b _ _ (hi h) eq
      · exact periodic_of_pair a b _ _ (hi h) eq.symm)

  have bounded_high_block (a b start Q : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
      (hQ : 2 ≤ Q)
      (divisors : ∀ i < 200000, stepDivisor (term a b (start + i) + term a b (start + i + 1)) ≤ Q)
      (high : ∀ i < 200000, 8050 * (Q ^ 200000) ^ 3 < height a b (start + i)) :
      height a b (start + 200000) ≤ height a b start := by
    let H (i : ℕ) := height a b (start + i)
    let P (i : ℕ) := smooth (term a b (start + i) + term a b (start + i + 1))
    have hfew : count P 200000 ≤ 3 := high_block_sparse a b start Q 200000 ha hb hc hQ divisors high
    have hg (i : ℕ) (_ : i < 200000) (_ : P i) : H (i + 1) ≤ 3220 * H i := by
      simpa only [H, height, ← Nat.add_assoc] using step_score a b (start + i) ha hb
    have hd (i : ℕ) (_ : i < 200000) (h : ¬ P i) : 10000 * H (i + 1) ≤ 9997 * H i := by
      obtain ⟨p, hp⟩ := not_forall.mp h
      obtain ⟨hm, hlt⟩ := Classical.not_imp.mp hp
      have h₀ := positive_term a b (start + i) ha hb
      have h₁ := positive_term a b (start + i + 1) ha hb
      exact (contraction h₀ h₁ ⟨p, hm, lt_of_not_ge hlt⟩).2
    simpa only [H, Nat.add_zero] using sparse_block H P hfew hg hd

  have maximum_index (f : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
      ∃ j < n, ∀ i < n, f i ≤ f j := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hz : n = 0
      · refine ⟨0, by omega, ?_⟩
        intro i hi
        have h : i = 0 := by omega
        simp [h]
      obtain ⟨j, hj, h⟩ := ih (by omega)
      rcases le_total (f n) (f j) with hn | hn
      · exact ⟨j, by omega, fun i hi => by
          by_cases hi' : i = n
          · simpa [hi'] using hn
          · exact h i (by omega)⟩
      · exact ⟨n, by omega, fun i hi => by
          by_cases hi' : i = n
          · simp [hi']
          · exact (h i (by omega)).trans hn⟩

  have height_growth (a b i n : ℕ) (ha : 0 < a) (hb : 0 < b) :
      height a b (i + n) ≤ 3220 ^ n * height a b i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc
        _ ≤ 3220 * height a b (i + n) := step_score a b (i + n) ha hb
        _ ≤ 3220 * (3220 ^ n * height a b i) := Nat.mul_le_mul_left _ ih
        _ = _ := by ac_rfl

  have compare_growing_block (a b start L i j : ℕ) (ha : 0 < a) (hb : 0 < b)
      (hi : i ≤ L) (hj : j ≤ L) (grow : height a b start < height a b (start + L)) :
      height a b (start + i) ≤ (3220 ^ L) ^ 2 * height a b (start + j) := by
    have hoff : start + j + (L - j) = start + L := by omega
    have hback : height a b (start + L) ≤ 3220 ^ L * height a b (start + j) := by
      rw [← hoff]
      refine (height_growth a b (start + j) (L - j) ha hb).trans ?_
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      _ ≤ 3220 ^ i * height a b start := height_growth a b start i ha hb
      _ ≤ 3220 ^ L * height a b start := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)
      _ ≤ 3220 ^ L * (3220 ^ L * height a b (start + j)) :=
        Nat.mul_le_mul_left _ (grow.le.trans hback)
      _ = _ := by rw [pow_two, Nat.mul_assoc]

  have late_growth (a b M L : ℕ) (hL : 0 < L) (hn : ¬ EventuallyPeriodic a b) :
      ∃ start ≥ M, height a b start < height a b (start + L) := by
    by_contra h
    have dec (i : ℕ) (hi : M ≤ i) : height a b (i + L) ≤ height a b i :=
      le_of_not_gt (fun hg => h ⟨i, hi, hg⟩)
    have all (k : ℕ) : height a b (M + L * k) ≤ height a b M := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact (dec _ (by omega)).trans ih
    obtain ⟨U, hu⟩ := eventually_high a b (height a b M) hn
    have hle : U ≤ M + L * U := by
      have hmul := Nat.mul_le_mul_right U (Nat.succ_le_of_lt hL)
      omega
    exact (hu _ hle).not_ge (all U)

  have arbitrarily_late_divisors_of_polynomial_size (a b M : ℕ)
      (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hn : ¬ EventuallyPeriodic a b) :
      ∃ i ≥ M, let q := stepDivisor (term a b i + term a b (i + 1))
        2 < q ∧ height a b i ≤ (3220 ^ (200000 : ℕ)) ^ 2 * (8050 * (q ^ 200000) ^ 3) := by
    let L := 200000
    let B := 8050 * ((2 : ℕ) ^ L) ^ 3
    obtain ⟨N, high⟩ := eventually_high a b B hn
    obtain ⟨start, hs, grow⟩ := late_growth a b (max M N) L (by decide) hn
    let d (i : ℕ) := stepDivisor (term a b (start + i) + term a b (start + i + 1))
    obtain ⟨i, hi, maxd⟩ := maximum_index d L (by decide)
    have hsN : N ≤ start := (le_max_right _ _).trans hs
    have hbig : 2 < d i := by
      by_contra! small
      have hg := bounded_high_block a b start 2 ha hb hc (by decide)
        (fun j hj => (maxd j hj).trans small) (fun j _ => high _ (hsN.trans (Nat.le_add_right start j)))
      exact grow.not_ge hg
    have less : ∃ j < L, height a b (start + j) ≤ 8050 * ((d i) ^ L) ^ 3 := by
      by_contra! h
      exact grow.not_ge (bounded_high_block a b start (d i) ha hb hc (by omega) maxd h)
    obtain ⟨j, hj, hsmall⟩ := less
    refine ⟨start + i, (le_max_left _ _).trans (hs.trans (by omega)), hbig, ?_⟩
    exact (compare_growing_block a b start L i j ha hb hi.le hj.le grow).trans
      (Nat.mul_le_mul_left _ hsmall)

  have composite_divisor (s : ℕ) (hs : 2 ≤ s) (hp : ¬ s.Prime) :
      (stepDivisor s).Prime ∧ ∀ q, q.Prime → q ∣ s → q ≤ stepDivisor s := by
    have hn := (Nat.primeFactorsList_ne_nil s).mpr (by omega)
    have lastD (l : List ℕ) (h : l ≠ []) : l.getLastD 1 = l.getLast h := by
      cases l <;> first | contradiction | rfl
    simp only [stepDivisor, if_neg hp, lastD _ hn]
    refine ⟨Nat.prime_of_mem_primeFactorsList (List.getLast_mem hn), ?_⟩
    intro q hq hd
    apply (List.isChain_iff_pairwise.mp (Nat.isChain_primeFactorsList s)).rel_getLast
    exact (Nat.mem_primeFactorsList (by omega)).mpr ⟨hq, hd⟩

  have reduceSum_even_iff (s : ℕ) (hs : 2 ≤ s) : 2 ∣ reduceSum s ↔ 2 ∣ s := by
    by_cases hprime : s.Prime
    · simp [reduceSum, hprime]
    let c := reduceSum s
    let q := stepDivisor s
    obtain ⟨hqp, hlarge⟩ := composite_divisor s hs hprime
    have hprod : q * c = s := (divisor_spec hs).2
    change 2 ∣ c ↔ 2 ∣ s
    constructor
    · intro h
      rw [← hprod]
      exact dvd_mul_of_dvd_right h _
    intro h
    by_cases hq : q = 2
    · have hc : 1 < c := by
        by_contra! hn
        have he : c = 0 ∨ c = 1 := by omega
        rcases he with he | he
        · rw [he, Nat.mul_zero] at hprod
          omega
        · rw [he, Nat.mul_one] at hprod
          exact hprime (hprod ▸ hqp)
      by_contra hn
      let p := c.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ c := Nat.minFac_dvd _
      have hpne : p ≠ 2 := fun he => hn (he ▸ hpd)
      have hps : p ∣ s := hprod ▸ dvd_mul_of_dvd_right hpd q
      have hnle : p ≤ q := hlarge p hp hps
      have hp₂ := hp.two_le
      omega
    · have hnot : ¬ 2 ∣ q := by
        intro hdiv
        rcases (Nat.dvd_prime hqp).mp hdiv with h | h
        · omega
        · exact hq h.symm
      rw [← hprod] at h
      exact (Nat.prime_two.dvd_mul.mp h).resolve_left hnot

  have even_orbit (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (ha₂ : 2 ∣ a) (hb₂ : 2 ∣ b) :
      EventuallyPeriodic a b := by
    have all (i : ℕ) :
        2 ∣ term a b i ∧ 2 ∣ term a b (i + 1) ∧ max (term a b i) (term a b (i + 1)) ≤ max a b := by
      induction i with
      | zero => exact ⟨ha₂, hb₂, le_rfl⟩
      | succ i ih =>
        let x := term a b i
        let y := term a b (i + 1)
        let s := x + y
        let z := reduceSum s
        have hx := positive_term a b i ha hb
        have hy := positive_term a b (i + 1) ha hb
        have hs₂ : 2 ∣ s := dvd_add ih.1 ih.2.1
        have hs : 2 < s := by
          have hx₂ := Nat.le_of_dvd hx ih.1
          have hy₂ := Nat.le_of_dvd hy ih.2.1
          dsimp [s, x, y]
          omega
        have hnp : ¬ s.Prime := by
          intro hp
          rcases (Nat.dvd_prime hp).mp hs₂ with h | h <;> omega
        have htwo := (composite_divisor s (by omega) hnp).1.two_le
        have he : stepDivisor s * z = s := (divisor_spec (by omega)).2
        have hbnd := Nat.mul_le_mul_right z htwo
        change 2 ∣ y ∧ 2 ∣ z ∧ max y z ≤ max a b
        refine ⟨ih.2.1, (reduceSum_even_iff s (by omega)).mpr hs₂, ?_⟩
        have h₁ : x ≤ max a b := (le_max_left _ _).trans ih.2.2
        have h₂ : y ≤ max a b := (le_max_right _ _).trans ih.2.2
        rw [he] at hbnd
        apply max_le h₂
        dsimp [s] at hbnd
        omega
    by_contra hn
    obtain ⟨N, high⟩ := eventually_high a b (1610 * max a b) hn
    exact (high N le_rfl).not_ge ((score_le _ _).trans (Nat.mul_le_mul_left _ (all N).2.2))

  have strict_step (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
      (hne : ¬ (2 ∣ x ∧ 2 ∣ y)) (hnc : ¬ x.Coprime y) : reduceSum (x + y) < max x y := by
    let g := x.gcd y
    let p := g.minFac
    have hgn : g ≠ 1 := hnc
    have hp : p.Prime := Nat.minFac_prime hgn
    have hpd := Nat.minFac_dvd g
    have hpx := hpd.trans (Nat.gcd_dvd_left x y)
    have hpy := hpd.trans (Nat.gcd_dvd_right x y)
    have hne₂ : p ≠ 2 := fun e => hne ⟨e ▸ hpx, e ▸ hpy⟩
    have hp₃ : 3 ≤ p := by have := hp.two_le; omega
    have hps := dvd_add hpx hpy
    have hn : ¬ (x + y).Prime := by
      intro h
      rcases (Nat.dvd_prime h).mp hps with e | e
      · omega
      · have hleft := Nat.le_of_dvd hx hpx
        omega
    have hq : 3 ≤ stepDivisor (x + y) := hp₃.trans ((composite_divisor _ (by omega) hn).2 p hp hps)
    let z := reduceSum (x + y)
    have hprod : stepDivisor (x + y) * z = x + y := (divisor_spec (by omega)).2
    have hbound := Nat.mul_le_mul_right z hq
    rw [hprod] at hbound
    have h₁ := le_max_left x y
    have h₂ := le_max_right x y
    change z < max x y
    omega

  have enters_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hseed : ¬ (2 ∣ a ∧ 2 ∣ b)) :
      ∃ i, (term a b i).Coprime (term a b (i + 1)) := by
    classical
    have oddEnough (i : ℕ) : ¬ (2 ∣ term a b i ∧ 2 ∣ term a b (i + 1)) := by
      induction i with
      | zero => exact hseed
      | succ i ih =>
        intro h
        have h₀ := positive_term a b i ha hb
        have h₁ := positive_term a b (i + 1) ha hb
        have hs := (reduceSum_even_iff (term a b i + term a b (i + 1)) (by omega)).mp h.2
        exact ih ⟨(Nat.dvd_add_iff_left h.1).mpr hs, h.1⟩
    by_contra hnone
    have descent (i : ℕ) : term a b (i + 2) < max (term a b i) (term a b (i + 1)) :=
      strict_step _ _ (positive_term a b i ha hb) (positive_term a b (i + 1) ha hb)
        (oddEnough i) (fun h => hnone ⟨i, h⟩)
    let M (i : ℕ) := max (term a b i) (term a b (i + 1))
    have hsome : ∃ m : ℕ, ∃ i, M i = m := ⟨M 0, 0, rfl⟩
    obtain ⟨i, hi⟩ := Nat.find_spec hsome
    have hmin : M i ≤ M (i + 2) := hi.trans_le (Nat.find_min' hsome ⟨i + 2, rfl⟩)
    have hmono : M (i + 1) ≤ M i := max_le (le_max_right _ _) (descent i).le
    have hlt : M (i + 2) < M i := max_lt (descent i) ((descent (i + 1)).trans_le hmono)
    exact hlt.not_ge hmin

  have lift_tail (a b i : ℕ) (h : EventuallyPeriodic (term a b i) (term a b (i + 1))) :
      EventuallyPeriodic a b := by
    obtain ⟨s, d, hd, hp⟩ := h
    refine ⟨i + s, d, hd, ?_⟩
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ n)
    simpa only [shift, Nat.add_assoc] using hp k (by omega)

  have target_iff_coprime : (type_of% @OMA.S_oeis_a117339.main) ↔
      (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → EventuallyPeriodic a b) := by
    constructor
    · exact fun h a b ha hb _ => h a b ha hb
    · intro h a b ha hb
      by_cases he : 2 ∣ a ∧ 2 ∣ b
      · exact even_orbit a b ha hb he.1 he.2
      · obtain ⟨i, hc⟩ := enters_coprime a b ha hb he
        exact lift_tail a b i (h _ _ (positive_term a b i ha hb) (positive_term a b (i + 1) ha hb) hc)

  have prefix_bound (f : ℕ → ℕ) (n : ℕ) : ∃ B, ∀ k ≤ n, f k ≤ B := by
    induction n with
    | zero => exact ⟨f 0, fun k h => by have he : k = 0 := Nat.eq_zero_of_le_zero h; simp [he]⟩
    | succ n ih =>
      obtain ⟨B, h⟩ := ih
      refine ⟨max B (f (n + 1)), fun k hk => ?_⟩
      by_cases hl : k ≤ n
      · exact (h _ hl).trans (le_max_left _ _)
      · have he : k = n + 1 := by omega
        simp [he]

  have bounded_terms (a b : ℕ) (h : EventuallyPeriodic a b) :
      ∃ B, ∀ i, term a b i ≤ B := by
    obtain ⟨s, d, hd, hp⟩ := h
    obtain ⟨B, hB⟩ := prefix_bound (term a b) (s + d)
    refine ⟨B, fun i => ?_⟩
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i ≤ s + d
      · exact hB i hi
      · have he : i - d + d = i := by omega
        rw [← he, hp (i - d) (by omega)]
        exact ih (i - d) (by omega)

  let largeDivisorThreshold (q : ℕ) : ℕ := 2 * ((3220 ^ (200000 : ℕ)) ^ 2 * (8050 * (q ^ 200000) ^ 3))

  let EvenLargeDivisorBound : Prop := H1

  let OddLargeDivisorBound : Prop := H2

  have target_iff_parity_divisor_bounds : (type_of% @OMA.S_oeis_a117339.main) ↔
      EvenLargeDivisorBound ∧ OddLargeDivisorBound := by
    rw [target_iff_coprime]
    constructor
    · intro h
      have hs (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
          ∃ B, ∀ i, term a b i + term a b (i + 1) ≤ B := by
        obtain ⟨B, hB⟩ := bounded_terms a b (h a b ha hb hc)
        exact ⟨B + B, fun i => Nat.add_le_add (hB i) (hB (i + 1))⟩
      exact ⟨fun a b ha hb hc => by
          obtain ⟨B, hB⟩ := hs a b ha hb hc
          exact ⟨B, fun i _ _ => hB i⟩,
        fun a b ha hb hc => by
          obtain ⟨B, hB⟩ := hs a b ha hb hc
          exact ⟨B, fun i _ _ => hB i⟩⟩
    · rintro ⟨evenBound, oddBound⟩ a b ha hb hc
      obtain ⟨B₀, h₀⟩ := evenBound a b ha hb hc
      obtain ⟨B₁, h₁⟩ := oddBound a b ha hb hc
      by_contra hn
      obtain ⟨M, high⟩ := eventually_high a b (1610 * max B₀ B₁) hn
      obtain ⟨i, hi, _, hq⟩ := arbitrarily_late_divisors_of_polynomial_size a b M ha hb hc hn
      let x := term a b i
      let y := term a b (i + 1)
      let s := x + y
      have hs : s ≤ largeDivisorThreshold (stepDivisor s) := by
        have hl := (score_ge x y)
        have hsH : s ≤ 2 * height a b i := by
          have hx := (le_max_left x y).trans hl
          have hy := (le_max_right x y).trans hl
          change x ≤ height a b i at hx
          change y ≤ height a b i at hy
          dsimp [s]
          omega
        exact hsH.trans (Nat.mul_le_mul_left 2 hq)
      have hB : s ≤ max B₀ B₁ := by
        by_cases he : 2 ∣ s
        · exact (h₀ i he hs).trans (le_max_left _ _)
        · exact (h₁ i he hs).trans (le_max_right _ _)
      have hm : max x y ≤ s := by dsimp [s]; exact max_le (Nat.le_add_right x y) (Nat.le_add_left y x)
      exact (high i hi).not_ge ((score_le x y).trans (Nat.mul_le_mul_left _ (hm.trans hB)))

  intro h1 h2
  exact target_iff_parity_divisor_bounds.mpr ⟨h1, h2⟩

end OMA.R_oeis_a117339_R3
