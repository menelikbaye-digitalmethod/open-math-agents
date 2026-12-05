import OMAStatements.S_oeis_a238016

open OMA.S_oeis_a238016
open scoped BigOperators

namespace OMA_Proof_a238016

private lemma partitionsAtMost_one (m : ℕ) : partitionsAtMost 1 m = 1 := by
  unfold partitionsAtMost
  rw [Fintype.card_eq_one_iff]
  let p0 : Nat.Partition m :=
    { parts := Multiset.replicate m 1
      parts_pos := fun {x} hx => by
        rw [Multiset.mem_replicate] at hx
        omega
      parts_sum := by simp }
  refine ⟨⟨p0, fun x hx => by
    rw [Multiset.mem_replicate] at hx
    omega⟩, ?_⟩
  rintro ⟨p, hp⟩
  apply Subtype.ext
  apply Nat.Partition.ext
  have hall : ∀ x ∈ p.parts, x = 1 := fun x hx => by
    have hpos := p.parts_pos hx
    have hle := hp x hx
    omega
  have hrep : p.parts = Multiset.replicate (Multiset.card p.parts) 1 :=
    Multiset.eq_replicate_card.mpr hall
  have hcard : Multiset.card p.parts = m := by
    have hsum := p.parts_sum
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    exact hsum
  rw [hrep, hcard]

private lemma partitionsAtMost_succ (n m : ℕ) :
    partitionsAtMost (n + 1) m =
      ∑ j ∈ Finset.range (m / (n + 1) + 1), partitionsAtMost n (m - (n + 1) * j) := by
  unfold partitionsAtMost
  let e : { p : Nat.Partition m // ∀ x ∈ p.parts, x ≤ n + 1 } ≃
      Σ j : Fin (m / (n + 1) + 1),
        { q : Nat.Partition (m - (n + 1) * j.1) // ∀ x ∈ q.parts, x ≤ n } :=
    { toFun := fun ⟨p, hp⟩ =>
        let j := p.parts.count (n + 1)
        have hdecomp : p.parts = p.parts.filter (· = n + 1) + p.parts.filter (· ≠ n + 1) :=
          (Multiset.filter_add_not (· = n + 1) p.parts).symm
        have hfilt_eq : p.parts.filter (· = n + 1) = Multiset.replicate j (n + 1) := by
          ext x
          rw [Multiset.count_filter, Multiset.count_replicate]
          split_ifs with h1 h2 h2
          · subst h1; rfl
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · rfl
        have hsum_eq : (n + 1) * j + (p.parts.filter (· ≠ n + 1)).sum = m := by
          have hs := p.parts_sum
          rw [hdecomp, Multiset.sum_add, hfilt_eq, Multiset.sum_replicate, smul_eq_mul,
            mul_comm j (n + 1)] at hs
          exact hs
        have hj_lt : j < m / (n + 1) + 1 := by
          have hle : (n + 1) * j ≤ m := by omega
          have : j ≤ m / (n + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr (by linarith)
          omega
        let q : Nat.Partition (m - (n + 1) * j) :=
          { parts := p.parts.filter (· ≠ n + 1)
            parts_pos := fun {x} hx => p.parts_pos (Multiset.mem_filter.mp hx).1
            parts_sum := by omega }
        have hq : ∀ x ∈ q.parts, x ≤ n := fun x hx => by
          rcases Multiset.mem_filter.mp hx with ⟨hx1, hx2⟩
          have hle := hp x hx1
          omega
        ⟨⟨j, hj_lt⟩, ⟨q, hq⟩⟩
      invFun := fun ⟨⟨j, hj⟩, ⟨q, hq⟩⟩ =>
        have hle_mul : (n + 1) * j ≤ m := by
          have : j ≤ m / (n + 1) := by omega
          have := (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mp this
          linarith
        let p : Nat.Partition m :=
          { parts := Multiset.replicate j (n + 1) + q.parts
            parts_pos := fun {x} hx => by
              rcases Multiset.mem_add.mp hx with h1 | h2
              · rw [Multiset.mem_replicate] at h1; omega
              · exact q.parts_pos h2
            parts_sum := by
              rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum, mul_comm]
              dsimp only
              omega }
        have hp : ∀ x ∈ p.parts, x ≤ n + 1 := fun x hx => by
          rcases Multiset.mem_add.mp hx with h1 | h2
          · rw [Multiset.mem_replicate] at h1; omega
          · have := hq x h2; omega
        ⟨p, hp⟩
      left_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        apply Nat.Partition.ext
        dsimp only
        have hdecomp : p.parts = p.parts.filter (· = n + 1) + p.parts.filter (· ≠ n + 1) :=
          (Multiset.filter_add_not (· = n + 1) p.parts).symm
        have hfilt_eq : p.parts.filter (· = n + 1) =
            Multiset.replicate (p.parts.count (n + 1)) (n + 1) := by
          ext x
          rw [Multiset.count_filter, Multiset.count_replicate]
          split_ifs with h1 h2 h2
          · subst h1; rfl
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · rfl
        rw [← hfilt_eq, ← hdecomp]
      right_inv := fun ⟨⟨j, hj⟩, ⟨q, hq⟩⟩ => by
        have hnotmem : n + 1 ∉ q.parts := fun h => by have := hq (n + 1) h; omega
        have hcnt : (Multiset.replicate j (n + 1) + q.parts).count (n + 1) = j := by
          rw [Multiset.count_add, Multiset.count_replicate_self,
            Multiset.count_eq_zero.mpr hnotmem, add_zero]
        have hfilt : (Multiset.replicate j (n + 1) + q.parts).filter (· ≠ n + 1) = q.parts := by
          rw [Multiset.filter_add]
          have h1 : (Multiset.replicate j (n + 1)).filter (· ≠ n + 1) = 0 := by
            rw [Multiset.filter_eq_nil]
            intro x hx; rw [Multiset.mem_replicate] at hx; simp [hx.2]
          have h2 : q.parts.filter (· ≠ n + 1) = q.parts := by
            rw [Multiset.filter_eq_self]
            intro x hx; have := hq x hx; omega
          rw [h1, h2, zero_add]
        refine Sigma.ext (Fin.ext hcnt) ?_
        have hcast : ∀ (k1 k2 : ℕ) (hk : k1 = k2)
            (r1 : { q : Nat.Partition k1 // ∀ x ∈ q.parts, x ≤ n })
            (r2 : { q : Nat.Partition k2 // ∀ x ∈ q.parts, x ≤ n }),
            r1.1.parts = r2.1.parts → HEq r1 r2 := by
          rintro k _ rfl r1 r2 hp
          exact heq_of_eq (Subtype.ext (Nat.Partition.ext hp))
        exact hcast _ _ (congrArg (fun k => m - (n + 1) * k) hcnt) _ _ hfilt }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  exact Fin.sum_univ_eq_sum_range
    (fun j => Fintype.card { q : Nat.Partition (m - (n + 1) * j) // ∀ x ∈ q.parts, x ≤ n })
    (m / (n + 1) + 1)

private lemma pow_sub_eq_mul_sum (k : ℕ) (a b : ℝ) :
    b ^ (k + 1) - a ^ (k + 1) = (b - a) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hsplit : ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k + 1 - i) =
        b * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : k + 1 - i = (k - i) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hsplit]
    have h1 : (b - a) * (b * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)) =
        b * ((b - a) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)) := by ring
    rw [h1, ← ih, Nat.sub_self, pow_zero, mul_one]
    ring

private lemma pow_sub_le_mul (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ n - a ^ n ≤ (n : ℝ) * (b - a) * b ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [pow_sub_eq_mul_sum]
    have hterm : ∀ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) ≤ b ^ k := fun i hi => by
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : a ^ i ≤ b ^ i := pow_le_pow_left₀ ha hab i
      have h2 : 0 ≤ b ^ (k - i) := pow_nonneg (le_trans ha hab) _
      calc a ^ i * b ^ (k - i) ≤ b ^ i * b ^ (k - i) := mul_le_mul_of_nonneg_right h1 h2
        _ = b ^ (i + (k - i)) := (pow_add b i (k - i)).symm
        _ = b ^ k := by rw [Nat.add_sub_of_le hik]
    have hsum : ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) ≤ ((k + 1 : ℕ) : ℝ) * b ^ k := by
      calc ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)
          ≤ ∑ _i ∈ Finset.range (k + 1), b ^ k := Finset.sum_le_sum hterm
        _ = ((k + 1 : ℕ) : ℝ) * b ^ k := by simp
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hmul := mul_le_mul_of_nonneg_left hsum hba
    calc (b - a) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)
        ≤ (b - a) * (((k + 1 : ℕ) : ℝ) * b ^ k) := hmul
      _ = ((k + 1 : ℕ) : ℝ) * (b - a) * b ^ k := by ring

private lemma mul_le_pow_sub (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (n : ℝ) * (b - a) * a ^ (n - 1) ≤ b ^ n - a ^ n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [pow_sub_eq_mul_sum]
    have hterm : ∀ i ∈ Finset.range (k + 1), a ^ k ≤ a ^ i * b ^ (k - i) := fun i hi => by
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : a ^ (k - i) ≤ b ^ (k - i) := pow_le_pow_left₀ ha hab (k - i)
      have h2 : 0 ≤ a ^ i := pow_nonneg ha i
      calc a ^ k = a ^ (i + (k - i)) := by rw [Nat.add_sub_of_le hik]
        _ = a ^ i * a ^ (k - i) := pow_add a i (k - i)
        _ ≤ a ^ i * b ^ (k - i) := mul_le_mul_of_nonneg_left h1 h2
    have hsum : ((k + 1 : ℕ) : ℝ) * a ^ k ≤ ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
      calc ((k + 1 : ℕ) : ℝ) * a ^ k
          = ∑ _i ∈ Finset.range (k + 1), a ^ k := by simp
        _ ≤ ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := Finset.sum_le_sum hterm
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hmul := mul_le_mul_of_nonneg_left hsum hba
    calc ((k + 1 : ℕ) : ℝ) * (b - a) * a ^ k
        = (b - a) * (((k + 1 : ℕ) : ℝ) * a ^ k) := by ring
      _ ≤ (b - a) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := hmul

private def shiftC (n : ℕ) : ℝ := ((n * (n + 1) / 2 - 1 : ℕ) : ℝ)

private lemma shiftC_one : shiftC 1 = 0 := by unfold shiftC; norm_num

private lemma shiftC_succ {n : ℕ} (hn : 1 ≤ n) :
    shiftC (n + 1) = shiftC n + ((n + 1 : ℕ) : ℝ) := by
  unfold shiftC
  have h1 : 1 ≤ n * (n + 1) / 2 := by
    have : 2 ≤ n * (n + 1) := by nlinarith
    omega
  have h2 : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
    have heven : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
    rcases heven with ⟨k, hk⟩
    have h3 : (n + 1) * (n + 2) = 2 * (k + (n + 1)) := by linarith
    rw [hk, h3, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
  have h3 : (n + 1) * (n + 2) / 2 - 1 = (n * (n + 1) / 2 - 1) + (n + 1) := by omega
  rw [h3]; push_cast; ring

private lemma shiftC_nonneg (n : ℕ) : 0 ≤ shiftC n := by
  unfold shiftC; positivity

private lemma shiftC_le_sq (n : ℕ) : shiftC n ≤ (n : ℝ) ^ 2 := by
  unfold shiftC
  have h1 : n * (n + 1) / 2 - 1 ≤ n * n := by
    cases n with
    | zero => decide
    | succ k =>
      have : (k + 1) * (k + 1 + 1) ≤ 2 * ((k + 1) * (k + 1) + 1) := by nlinarith
      omega
  have h2 : ((n * (n + 1) / 2 - 1 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  nlinarith

private lemma partitionsAtMost_bounds {n : ℕ} (hn : 1 ≤ n) :
    ∀ m : ℕ,
      (m : ℝ) ^ (n - 1) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ)) ≤
        (partitionsAtMost n m : ℝ) ∧
      (partitionsAtMost n m : ℝ) ≤
        ((m : ℝ) + shiftC n) ^ (n - 1) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ)) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro m
      rw [partitionsAtMost_one, shiftC_one]
      simp
    | succ r =>
      have hk : 1 ≤ r + 1 := by omega
      have ih' := ih hk
      intro m
      set n := r + 1
      set d := n + 1
      set q := m / d
      set r0 := m % d
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by positivity
      have hfac_succ : (Nat.factorial d : ℝ) * (Nat.factorial n : ℝ) =
          (d : ℝ) * (n : ℝ) * ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ)) := by
        have hfn : Nat.factorial n = n * Nat.factorial (n - 1) :=
          (Nat.mul_factorial_pred (by omega)).symm
        have hfd : Nat.factorial d = d * Nat.factorial n := Nat.factorial_succ n
        rw [hfd, hfn]; push_cast; ring
      have hfac_succ_pos : (0 : ℝ) < (Nat.factorial d : ℝ) * (Nat.factorial n : ℝ) := by positivity
      have hm_eq : m = q * d + r0 := by
        have hdm : d * q + r0 = m := Nat.div_add_mod m d
        have hcomm : q * d = d * q := mul_comm q d
        omega
      have hr0_lt : r0 < d := Nat.mod_lt m (by omega)
      -- Reindex sum: ∑ j ∈ range (q+1), P(n, m - d*j) = ∑ k ∈ range (q+1), P(n, r0 + d*k)
      have hsum_P : (partitionsAtMost d m : ℝ) =
          ∑ i ∈ Finset.range (q + 1), (partitionsAtMost n (r0 + d * i) : ℝ) := by
        rw [partitionsAtMost_succ n m, Nat.cast_sum]
        rw [← Finset.sum_range_reflect (fun i => (partitionsAtMost n (r0 + d * i) : ℝ)) (q + 1)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have harg : m - d * j = r0 + d * (q - j) := by
          have h1 : d * (q - j) + d * j = d * q := by rw [← Nat.mul_add, Nat.sub_add_cancel hjq]
          have h2 : q * d = d * q := mul_comm q d
          omega
        simp only [Nat.add_sub_cancel_right]
        rw [harg]
      constructor
      · -- Lower bound
        have hlow_sum : (m : ℝ) ^ n ≤
            (n : ℝ) * (d : ℝ) * ∑ i ∈ Finset.range (q + 1), ((r0 + d * i : ℕ) : ℝ) ^ (n - 1) := by
          rw [Finset.mul_sum]
          have htelesc : ∀ t : ℕ,
              ((r0 + d * t : ℕ) : ℝ) ^ n ≤
                ∑ i ∈ Finset.range (t + 1),
                  (n : ℝ) * (d : ℝ) * ((r0 + d * i : ℕ) : ℝ) ^ (n - 1) := by
            intro t
            induction t with
            | zero =>
              rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.range_one, Finset.sum_singleton]
              simp only [Nat.mul_zero, add_zero]
              have h1 : (r0 : ℝ) ≤ (n : ℝ) * (d : ℝ) := by
                have hr0d : (r0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hr0_lt
                have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
                nlinarith
              have hpow : (r0 : ℝ) ^ n = (r0 : ℝ) * (r0 : ℝ) ^ (n - 1) :=
                pow_succ' (r0 : ℝ) r
              rw [hpow]
              exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg r0) (n - 1))
            | succ t iht =>
              rw [Finset.sum_range_succ]
              set a : ℝ := ((r0 + d * t : ℕ) : ℝ)
              set b : ℝ := ((r0 + d * (t + 1) : ℕ) : ℝ)
              have hba : b - a = (d : ℝ) := by push_cast [a, b]; ring
              have hstep := pow_sub_le_mul n (by positivity : 0 ≤ a) (by linarith [hd_pos] : a ≤ b)
              rw [hba] at hstep
              linarith
          have hq_spec := htelesc q
          have hm_cast : ((r0 + d * q : ℕ) : ℝ) = (m : ℝ) := by
            have : r0 + d * q = m := by linarith
            rw [this]
          rwa [hm_cast] at hq_spec
        have hdm1 : d - 1 = n := rfl
        rw [hdm1, div_le_iff₀ hfac_succ_pos, hsum_P, hfac_succ]
        have hterm : ∑ i ∈ Finset.range (q + 1), ((r0 + d * i : ℕ) : ℝ) ^ (n - 1) ≤
            ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ)) *
              ∑ i ∈ Finset.range (q + 1), (partitionsAtMost n (r0 + d * i) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have h := (ih' (r0 + d * i)).1
          rw [div_le_iff₀ hfac_pos] at h
          linarith
        have hmul := mul_le_mul_of_nonneg_left hterm (by positivity : 0 ≤ (n : ℝ) * (d : ℝ))
        linarith
      · -- Upper bound
        have hup_sum :
            (n : ℝ) * (d : ℝ) *
              ∑ i ∈ Finset.range (q + 1), (((r0 + d * i : ℕ) : ℝ) + shiftC n) ^ (n - 1) ≤
              ((m : ℝ) + shiftC d) ^ n := by
          rw [Finset.mul_sum]
          have htelesc : ∀ t : ℕ,
              ∑ i ∈ Finset.range (t + 1),
                (n : ℝ) * (d : ℝ) * (((r0 + d * i : ℕ) : ℝ) + shiftC n) ^ (n - 1) ≤
                (((r0 + d * (t + 1) : ℕ) : ℝ) + shiftC n) ^ n - ((r0 : ℝ) + shiftC n) ^ n := by
            intro t
            induction t with
            | zero =>
              rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.range_one, Finset.sum_singleton]
              simp only [Nat.mul_zero, add_zero, Nat.mul_one]
              set a : ℝ := (r0 : ℝ) + shiftC n
              set b : ℝ := ((r0 + d : ℕ) : ℝ) + shiftC n
              have hba : b - a = (d : ℝ) := by push_cast [a, b]; ring
              have ha0 : 0 ≤ a := by unfold a; linarith [shiftC_nonneg n, Nat.cast_nonneg (α := ℝ) r0]
              have hstep := mul_le_pow_sub n ha0 (by linarith [hd_pos] : a ≤ b)
              rw [hba] at hstep
              exact hstep
            | succ t iht =>
              rw [Finset.sum_range_succ]
              set a : ℝ := ((r0 + d * (t + 1) : ℕ) : ℝ) + shiftC n
              set b : ℝ := ((r0 + d * (t + 2) : ℕ) : ℝ) + shiftC n
              have hba : b - a = (d : ℝ) := by push_cast [a, b]; ring
              have ha0 : 0 ≤ a := by unfold a; linarith [shiftC_nonneg n, Nat.cast_nonneg (α := ℝ) (r0 + d * (t + 1))]
              have hstep := mul_le_pow_sub n ha0 (by linarith [hd_pos] : a ≤ b)
              rw [hba] at hstep
              linarith
          have hq_spec := htelesc q
          have hnonneg : 0 ≤ ((r0 : ℝ) + shiftC n) ^ n :=
            pow_nonneg (by linarith [shiftC_nonneg n]) n
          have htop : ((r0 + d * (q + 1) : ℕ) : ℝ) + shiftC n = (m : ℝ) + shiftC d := by
            have hd_def : d = n + 1 := rfl
            rw [hd_def, shiftC_succ hk]
            have h1 : r0 + (n + 1) * (q + 1) = m + (n + 1) := by
              have hc : q * (n + 1) = (n + 1) * q := mul_comm q (n + 1)
              have hm' : m = q * (n + 1) + r0 := hm_eq
              linarith
            rw [h1]; push_cast; ring
          rw [htop] at hq_spec
          linarith
        have hdm1 : d - 1 = n := rfl
        rw [hdm1, le_div_iff₀ hfac_succ_pos, hsum_P, hfac_succ]
        have hterm : ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ)) *
              ∑ i ∈ Finset.range (q + 1), (partitionsAtMost n (r0 + d * i) : ℝ) ≤
            ∑ i ∈ Finset.range (q + 1), (((r0 + d * i : ℕ) : ℝ) + shiftC n) ^ (n - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have h := (ih' (r0 + d * i)).2
          rw [le_div_iff₀ hfac_pos] at h
          linarith
        have hmul := mul_le_mul_of_nonneg_left hterm (by positivity : 0 ≤ (n : ℝ) * (d : ℝ))
        linarith

private theorem main_proved :
    ∀ (f : ℕ → ℕ), (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * (n : ℝ) ^ 4 ≤ (f n : ℝ)) →
      Filter.Tendsto
        (fun n => (partitionsAtMost n (f n) : ℝ) /
          (((f n : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ))))
        Filter.atTop (nhds 1) := by
  rintro f ⟨c, hc, N, hN⟩
  -- Squeeze between 1 and exp (1 / (c * n)) for all n ≥ max N 2
  have hupper_lim : Filter.Tendsto (fun n : ℕ => Real.exp (1 / (c * (n : ℝ))))
      Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (c * (n : ℝ))) Filter.atTop (nhds 0) := by
      have hmul : Filter.Tendsto (fun n : ℕ => c * (n : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hmul
    have hcomp := (Real.continuous_exp.tendsto 0).comp h0
    rw [Real.exp_zero] at hcomp
    exact hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max N 2)] with n hn
    have hnN : N ≤ n := le_trans (le_max_left N 2) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
    have hfn_pos : (0 : ℝ) < (f n : ℝ) := by
      have h1 := hN n hnN
      have h2 : (0 : ℝ) < c * (n : ℝ) ^ 4 := by positivity
      linarith
    have hdenom_pos : (0 : ℝ) <
        ((f n : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ)) := by
      positivity
    rw [le_div_iff₀ hdenom_pos, one_mul]
    exact (partitionsAtMost_bounds (show 1 ≤ n by omega) (f n)).1
  · filter_upwards [Filter.eventually_ge_atTop (max N 2)] with n hn
    have hnN : N ≤ n := le_trans (le_max_left N 2) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
    have hfn_ge : c * (n : ℝ) ^ 4 ≤ (f n : ℝ) := hN n hnN
    have hfn_pos : (0 : ℝ) < (f n : ℝ) := by
      have : (0 : ℝ) < c * (n : ℝ) ^ 4 := by positivity
      linarith
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by positivity
    have hdenom_pos : (0 : ℝ) <
        ((f n : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ)) := by
      positivity
    have hbd := (partitionsAtMost_bounds (show 1 ≤ n by omega) (f n)).2
    have hratio : (partitionsAtMost n (f n) : ℝ) /
        (((f n : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ))) ≤
        (1 + shiftC n / (f n : ℝ)) ^ (n - 1) := by
      rw [div_le_iff₀ hdenom_pos]
      have hrew : (1 + shiftC n / (f n : ℝ)) ^ (n - 1) *
          (((f n : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ))) =
          ((f n : ℝ) + shiftC n) ^ (n - 1) /
            ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ)) := by
        rw [← mul_div_assoc, ← mul_pow]
        congr 2
        field_simp
      rw [hrew]
      exact hbd
    have hexp1 : (1 + shiftC n / (f n : ℝ)) ^ (n - 1) ≤
        Real.exp (((n - 1 : ℕ) : ℝ) * (shiftC n / (f n : ℝ))) := by
      have h1 : 1 + shiftC n / (f n : ℝ) ≤ Real.exp (shiftC n / (f n : ℝ)) := by
        linarith [Real.add_one_le_exp (shiftC n / (f n : ℝ))]
      calc (1 + shiftC n / (f n : ℝ)) ^ (n - 1)
          ≤ (Real.exp (shiftC n / (f n : ℝ))) ^ (n - 1) :=
            pow_le_pow_left₀ (by have := shiftC_nonneg n; positivity) h1 (n - 1)
        _ = Real.exp (((n - 1 : ℕ) : ℝ) * (shiftC n / (f n : ℝ))) := by
            rw [← Real.exp_nat_mul]
    have hexp2 : ((n - 1 : ℕ) : ℝ) * (shiftC n / (f n : ℝ)) ≤ 1 / (c * (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hcn_pos : (0 : ℝ) < c * (n : ℝ) := by positivity
      have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hcsq : shiftC n ≤ (n : ℝ) ^ 2 := shiftC_le_sq n
      have hnum : ((n - 1 : ℕ) : ℝ) * shiftC n ≤ (n : ℝ) ^ 3 := by
        calc ((n - 1 : ℕ) : ℝ) * shiftC n ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
              mul_le_mul hnm1 hcsq (shiftC_nonneg n) (le_of_lt hn_pos)
          _ = (n : ℝ) ^ 3 := by ring
      rw [← mul_div_assoc, div_le_div_iff₀ hfn_pos hcn_pos, one_mul]
      calc ((n - 1 : ℕ) : ℝ) * shiftC n * (c * (n : ℝ))
          ≤ (n : ℝ) ^ 3 * (c * (n : ℝ)) := mul_le_mul_of_nonneg_right hnum (le_of_lt hcn_pos)
        _ = c * (n : ℝ) ^ 4 := by ring
        _ ≤ (f n : ℝ) := hfn_ge
    exact le_trans hratio (le_trans hexp1 (Real.exp_le_exp.mpr hexp2))

end OMA_Proof_a238016

theorem OMA.solution : type_of% @OMA.S_oeis_a238016.main :=
  OMA_Proof_a238016.main_proved
