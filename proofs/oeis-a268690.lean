import OMAStatements.S_oeis_a268690

/-!
The proof follows doraki697's argument for multiplier 3 in David Seelmann's
OEIS-linked discussion, extending it to arbitrary admissible multipliers.
https://www.reddit.com/r/math/comments/44vvkb/proving_a_sequence_of_integers_reaches_every/
-/

namespace Proof_S_oeis_a268690

open OMA.S_oeis_a268690 (terms)
open Function Set Filter
open scoped Topology

private def up (x : ℕ) : ℕ := (x + 1) / 2

private def current (M n : ℕ) : ℕ := (terms M n).getD 0 0

private lemma current_zero (M : ℕ) : current M 0 = 1 := rfl

private lemma terms_succ (M n : ℕ) :
    terms M (n + 1) = current M (n + 1) :: terms M n := rfl

private lemma current_succ (M n : ℕ) :
    current M (n + 1) =
      if up (current M n) ∈ terms M n then M * current M n else up (current M n) := rfl

private lemma current_pos {M : ℕ} (hM : 1 < M) (n : ℕ) : 0 < current M n := by
  induction n with
  | zero => simp [current_zero]
  | succ n ih =>
    rw [current_succ]
    split
    · exact Nat.mul_pos (by omega) ih
    · unfold up
      omega

private lemma current_mem (M n : ℕ) : current M n ∈ terms M n := by
  cases n with
  | zero => simp [current_zero, terms]
  | succ n => rw [terms_succ]; exact List.mem_cons_self

private lemma terms_mono (M : ℕ) {i j : ℕ} (h : i ≤ j) : terms M i ⊆ terms M j := by
  induction j, h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ j _ ih =>
    intro x hx
    rw [terms_succ]
    exact List.mem_cons_of_mem _ (ih hx)

private lemma up_current_mem (M n : ℕ) : up (current M n) ∈ terms M (n + 1) := by
  by_cases h : up (current M n) ∈ terms M n
  · exact terms_mono M (Nat.le_succ _) h
  · rw [terms_succ, current_succ, if_neg h]
    exact List.mem_cons_self

private lemma up_mem_of_mem {M n x : ℕ} (h : x ∈ terms M n) :
    up x ∈ terms M (n + 1) := by
  induction n with
  | zero =>
    have hx : x = 1 := by simpa [terms] using h
    subst x
    exact up_current_mem M 0
  | succ n ih =>
    rw [terms_succ] at h
    rcases List.mem_cons.mp h with h | h
    · subst x
      exact up_current_mem M (n + 1)
    · exact terms_mono M (Nat.le_succ _) (ih h)

private lemma up_closed {M n : ℕ} (h : up (current M n) ∈ terms M n) :
    ∀ x ∈ terms M n, up x ∈ terms M n := by
  intro x hx
  cases n with
  | zero =>
    have he : x = 1 := by simpa [terms] using hx
    subst x
    exact h
  | succ n =>
    rw [terms_succ] at hx
    rcases List.mem_cons.mp hx with hx | hx
    · simpa [hx] using h
    · exact up_mem_of_mem hx

private lemma iterate_up (x : ℕ) (hx : 0 < x) (k : ℕ) :
    (up^[k]) x = (x - 1) / 2 ^ k + 1 := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, ← Nat.div_div_eq_div_mul]
    unfold up
    omega

private def ancestor (x y : ℕ) : Prop := ∃ k : ℕ, (up^[k]) y = x

private lemma ancestor_refl (x : ℕ) : ancestor x x := ⟨0, rfl⟩

private lemma ancestor_up {x y : ℕ} (h : ancestor x (up y)) : ancestor x y := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩

private lemma iterate_up_eq_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    (up^[k]) y = x ↔ 2 ^ k * (x - 1) < y ∧ y ≤ 2 ^ k * x := by
  rw [iterate_up y hy]
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  constructor
  · intro h
    have hlo : x - 1 ≤ (y - 1) / 2 ^ k := by omega
    have hhi : (y - 1) / 2 ^ k < x := by omega
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm] at hlo
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm] at hhi
    omega
  · rintro ⟨hlo, hhi⟩
    have hl : x - 1 ≤ (y - 1) / 2 ^ k := by
      rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm]
      omega
    have hh : (y - 1) / 2 ^ k < x := by
      rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]
      omega
    omega

private lemma ancestor_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    ancestor x y ↔ ∃ k : ℕ, 2 ^ k * (x - 1) < y ∧ y ≤ 2 ^ k * x :=
  exists_congr (iterate_up_eq_iff hx hy)

private lemma ancestor_cancel {M x y : ℕ} (hM : 0 < M) (hx : 0 < x) (hy : 0 < y)
    (h : ancestor (M * x) (M * y)) : ancestor x y := by
  obtain ⟨k, hlo, hhi⟩ := (ancestor_iff (Nat.mul_pos hM hx) (Nat.mul_pos hM hy)).mp h
  refine (ancestor_iff hx hy).mpr ⟨k, ?_, ?_⟩
  · have hsub : M * (x - 1) ≤ M * x - 1 := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      omega
    have h' : M * (2 ^ k * (x - 1)) < M * y := by
      calc
        M * (2 ^ k * (x - 1)) = 2 ^ k * (M * (x - 1)) := by ac_rfl
        _ ≤ 2 ^ k * (M * x - 1) := Nat.mul_le_mul_left _ hsub
        _ < M * y := hlo
    exact Nat.lt_of_mul_lt_mul_left h'
  · apply Nat.le_of_mul_le_mul_left (c := M) _ hM
    calc
      M * y ≤ 2 ^ k * (M * x) := hhi
      _ = M * (2 ^ k * x) := by ac_rfl

private lemma ancestor_mem {M n x y : ℕ} (hclosed : ∀ z ∈ terms M n, up z ∈ terms M n)
    (hy : y ∈ terms M n) (h : ancestor x y) : x ∈ terms M n := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => exact hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih

-- At the first entry into the halving tree rooted at M * x, the preceding
-- prefix is closed under halving and contains a descendant of x.
private lemma earlier_of_ancestor_mul {M : ℕ} (hM : 1 < M) {x : ℕ} (hx : 0 < x)
    (n : ℕ) : (∃ y ∈ terms M n, ancestor (M * x) y) → ∃ j < n, x ∈ terms M j := by
  intro h
  induction n with
  | zero =>
    obtain ⟨y, hy, h⟩ := h
    have hy' : y = 1 := by simpa [terms] using hy
    subst y
    obtain ⟨k, hk⟩ := h
    rw [iterate_up 1 (by decide)] at hk
    simp at hk
    have hlarge : 1 < M * x := by
      calc
        1 < M := hM
        _ = M * 1 := by simp
        _ ≤ M * x := Nat.mul_le_mul_left _ hx
    omega
  | succ n ih =>
    obtain ⟨y, hy, h⟩ := h
    rw [terms_succ] at hy
    rcases List.mem_cons.mp hy with hy | hy
    · subst y
      rw [current_succ] at h
      split at h
      next hc =>
        refine ⟨n, Nat.lt_succ_self _, ancestor_mem (up_closed hc) (current_mem M n) ?_⟩
        exact ancestor_cancel (by omega) hx (current_pos hM n) h
      next hc =>
        obtain ⟨j, hj, hm⟩ := ih ⟨current M n, current_mem M n, ancestor_up h⟩
        exact ⟨j, by omega, hm⟩
    · obtain ⟨j, hj, hm⟩ := ih ⟨y, hy, h⟩
      exact ⟨j, by omega, hm⟩

private lemma current_fresh {M : ℕ} (hM : 1 < M) (n : ℕ) :
    current M (n + 1) ∉ terms M n := by
  induction n with
  | zero =>
    rw [current_succ]
    simp [current_zero, up, terms]
    omega
  | succ n ih =>
    rw [current_succ]
    split
    next hc =>
      intro h
      obtain ⟨j, hj, hm⟩ := earlier_of_ancestor_mul hM (current_pos hM (n + 1)) (n + 1)
        ⟨_, h, ancestor_refl _⟩
      exact ih (terms_mono M (by omega) hm)
    next hc => exact hc

private lemma current_injective {M : ℕ} (hM : 1 < M) : Injective (current M) := by
  have hne (i j : ℕ) (h : i < j) : current M i ≠ current M j := by
    cases j with
    | zero => omega
    | succ j =>
      intro he
      exact current_fresh hM j (he ▸ terms_mono M (by omega) (current_mem M i))
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact (hne i j h hij).elim
  · exact h
  · exact (hne j i h hij.symm).elim

private lemma seq_succ (M n : ℕ) : OMA.S_oeis_a268690.seq M (n + 1) = current M n := by
  have hlen (k : ℕ) : (terms M k).length = k + 1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [terms_succ, ih]
  unfold OMA.S_oeis_a268690.seq
  rw [Nat.add_sub_cancel, terms_succ, List.reverse_cons, List.getD_append]
  · rw [List.getD_reverse n (by rw [hlen]; omega)]
    simp [hlen, current]
  · rw [List.length_reverse, hlen]
    omega

private abbrev ready (M n : ℕ) : Prop := up (current M n) ∈ terms M n

private lemma current_mul {M n : ℕ} (h : ready M n) :
    current M (n + 1) = M * current M n := by
  rw [current_succ, if_pos h]

private lemma current_up {M n : ℕ} (h : ¬ ready M n) :
    current M (n + 1) = up (current M n) := by
  rw [current_succ, if_neg h]

private lemma eventually_ready {M : ℕ} (hM : 1 < M) (n : ℕ) :
    ∃ k, ready M (n + k) := by
  by_contra! h
  have down (k : ℕ) : current M (n + k) + k ≤ current M n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n + (k + 1) = n + k + 1 by omega, current_up (h k)]
      have hne : current M (n + k) ≠ 1 := by
        intro he
        apply h k
        change up (current M (n + k)) ∈ terms M (n + k)
        rw [he]
        simpa only [he, show up 1 = 1 by decide] using current_mem M (n + k)
      have hp := current_pos hM (n + k)
      unfold up
      omega
  have hp := current_pos hM (n + current M n)
  have h' := down (current M n)
  omega

private def wait {M : ℕ} (hM : 1 < M) (n : ℕ) : ℕ :=
  Nat.find (eventually_ready hM n)

private lemma wait_ready {M : ℕ} (hM : 1 < M) (n : ℕ) :
    ready M (n + wait hM n) := Nat.find_spec (eventually_ready hM n)

private lemma wait_run {M : ℕ} (hM : 1 < M) (n k : ℕ) (hk : k ≤ wait hM n) :
    (up^[k]) (current M n) = current M (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnot : ¬ ready M (n + k) :=
      Nat.find_min (eventually_ready hM n) (by omega : k < wait hM n)
    rw [Function.iterate_succ_apply', ih (by omega), ← Nat.add_assoc, current_up hnot]

-- These are the indices just before each multiplication, beginning at 1.
private def checkpoint {M : ℕ} (hM : 1 < M) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (checkpoint hM i + 1) + wait hM (checkpoint hM i + 1)

private lemma checkpoint_mono {M : ℕ} (hM : 1 < M) : StrictMono (checkpoint hM) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [checkpoint]
  omega

private lemma checkpoint_ready {M : ℕ} (hM : 1 < M) (n : ℕ) :
    ready M (checkpoint hM n) := by
  cases n with
  | zero => simp [checkpoint, ready, current_zero, terms, up]
  | succ n => exact wait_ready hM _

private def blockValue {M : ℕ} (hM : 1 < M) (n : ℕ) : ℕ :=
  current M (checkpoint hM n)

private lemma blockValue_pos {M : ℕ} (hM : 1 < M) (n : ℕ) :
    0 < blockValue hM n := current_pos hM _

private lemma blockValue_tendsto {M : ℕ} (hM : 1 < M) :
    Tendsto (blockValue hM) atTop atTop :=
  ((current_injective hM).comp (checkpoint_mono hM).injective).nat_tendsto_atTop

private def divisions {M : ℕ} (hM : 1 < M) (n : ℕ) : ℕ :=
  wait hM (checkpoint hM n + 1)

private lemma block_bounds {M : ℕ} (hM : 1 < M) (n : ℕ) :
    2 ^ divisions hM n * (blockValue hM (n + 1) - 1) < M * blockValue hM n ∧
    M * blockValue hM n ≤ 2 ^ divisions hM n * blockValue hM (n + 1) := by
  have hd : (up^[divisions hM n]) (M * blockValue hM n) = blockValue hM (n + 1) := by
    simpa only [blockValue, divisions, checkpoint, current_mul (checkpoint_ready hM n)]
      using wait_run hM (checkpoint hM n + 1) _ le_rfl
  exact (iterate_up_eq_iff (blockValue_pos hM (n + 1))
    (Nat.mul_pos (by omega) (blockValue_pos hM n)) (divisions hM n)).mp hd

private abbrev LogCircle := AddCircle (Real.log 2)

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private noncomputable def logClass (n : ℕ) : LogCircle := (Real.log (n : ℝ) : LogCircle)

-- Rounding during one block of halvings contributes less than one to
-- its final integer. The resulting ratio tends to one.
private noncomputable def blockRatio {M : ℕ} (hM : 1 < M) (n : ℕ) : ℝ :=
  ((M : ℝ) * blockValue hM n / 2 ^ divisions hM n) / blockValue hM (n + 1)

private lemma blockRatio_bounds {M : ℕ} (hM : 1 < M) (n : ℕ) :
    1 - (blockValue hM (n + 1) : ℝ)⁻¹ ≤ blockRatio hM n ∧ blockRatio hM n ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := block_bounds hM n
  have h₁ : 0 < (blockValue hM (n + 1) : ℝ) := by exact_mod_cast blockValue_pos hM (n + 1)
  have hdiv : 0 < (2 : ℝ) ^ divisions hM n := by positivity
  have hlo' :
      (2 : ℝ) ^ divisions hM n * ((blockValue hM (n + 1) : ℝ) - 1) <
      (M : ℝ) * blockValue hM n := by
    have he : (↑(blockValue hM (n + 1) - 1) : ℝ) = (blockValue hM (n + 1) : ℝ) - 1 :=
      by simp [Nat.cast_sub (blockValue_pos hM (n + 1))]
    rw [← he]
    exact_mod_cast hlo
  have hhi' :
      (M : ℝ) * blockValue hM n ≤ (2 : ℝ) ^ divisions hM n * blockValue hM (n + 1) := by
    exact_mod_cast hhi
  unfold blockRatio
  constructor
  · have hin : 1 - (blockValue hM (n + 1) : ℝ)⁻¹ =
        ((blockValue hM (n + 1) : ℝ) - 1) / blockValue hM (n + 1) := by
      field_simp
    rw [hin]
    apply (div_le_div_iff_of_pos_right h₁).2
    exact (le_div_iff₀ hdiv).2 (by simpa only [mul_comm] using hlo'.le)
  · apply (div_le_iff₀ h₁).2
    rw [one_mul]
    exact (div_le_iff₀ hdiv).2 (by simpa only [mul_comm] using hhi')

private lemma blockRatio_tendsto {M : ℕ} (hM : 1 < M) :
    Tendsto (blockRatio hM) atTop (𝓝 1) := by
  have hb : Tendsto (fun n => (blockValue hM (n + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((blockValue_tendsto hM).comp (tendsto_add_atTop_nat 1))
  have hv : Tendsto (fun n => (blockValue hM (n + 1) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hb
  have hl : Tendsto (fun n => 1 - (blockValue hM (n + 1) : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (blockRatio_bounds hM n).1) (fun n => (blockRatio_bounds hM n).2)

private lemma block_increment {M : ℕ} (hM : 1 < M) (n : ℕ) :
    logClass (blockValue hM (n + 1)) - logClass (blockValue hM n) =
      (Real.log (M : ℝ) : LogCircle) - (Real.log (blockRatio hM n) : LogCircle) := by
  have hMp : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have h₀ : (blockValue hM n : ℝ) ≠ 0 := by exact_mod_cast (blockValue_pos hM n).ne'
  have h₁ : (blockValue hM (n + 1) : ℝ) ≠ 0 :=
    by exact_mod_cast (blockValue_pos hM (n + 1)).ne'
  have hp : (2 : ℝ) ^ divisions hM n ≠ 0 := by positivity
  have hlog : Real.log (blockRatio hM n) =
      Real.log (M : ℝ) + Real.log (blockValue hM n : ℝ) -
        (divisions hM n : ℝ) * Real.log 2 - Real.log (blockValue hM (n + 1) : ℝ) := by
    unfold blockRatio
    rw [Real.log_div (div_ne_zero (mul_ne_zero hMp h₀) hp) h₁,
      Real.log_div (mul_ne_zero hMp h₀) hp, Real.log_mul hMp h₀, Real.log_pow]
  have hk : (((divisions hM n : ℝ) * Real.log 2) : LogCircle) = 0 := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, nsmul_zero]
  unfold logClass
  rw [hlog]
  simp only [AddCircle.coe_sub, AddCircle.coe_add, hk]
  abel_nf

private lemma block_increment_tendsto {M : ℕ} (hM : 1 < M) :
    Tendsto (fun n => logClass (blockValue hM (n + 1)) - logClass (blockValue hM n))
      atTop (𝓝 (Real.log (M : ℝ) : LogCircle)) := by
  have hlog : Tendsto (fun n => Real.log (blockRatio hM n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp (blockRatio_tendsto hM)
  have hcoe : Tendsto (fun n => (Real.log (blockRatio hM n) : LogCircle)) atTop (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => (x : LogCircle)) := AddCircle.continuous_mk' _
    simpa only [Function.comp_def, AddCircle.coe_zero] using hc.continuousAt.tendsto.comp hlog
  simp_rw [block_increment hM]
  simpa using tendsto_const_nhds.sub hcoe

private lemma dense_rotation {M : ℕ} (hM : 1 < M) (hnp : ∀ k : ℕ, M ≠ 2 ^ k) :
    DenseRange (fun z : ℤ => z • (Real.log (M : ℝ) : LogCircle)) := by
  let : Fact (0 < Real.log 2) := ⟨log_two_pos⟩
  apply AddCircle.denseRange_zsmul_iff.mpr
  by_contra ho
  let b := addOrderOf (Real.log (M : ℝ) : LogCircle)
  have hb : 0 < b := Nat.pos_of_ne_zero ho
  have hzero : b • (Real.log (M : ℝ) : LogCircle) = 0 := addOrderOf_nsmul_eq_zero _
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨k, hk⟩ := hzero
  rw [zsmul_eq_mul, nsmul_eq_mul] at hk
  have hM' : 1 < (M : ℝ) := by exact_mod_cast hM
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos hM'
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hk' : 0 < (k : ℝ) := (mul_pos_iff_of_pos_right log_two_pos).1 (hk ▸ mul_pos hb' hlogM)
  have hkn : 0 ≤ k := by exact_mod_cast hk'.le
  have hkcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hkn
  have hpowlog : Real.log ((2 : ℝ) ^ k.toNat) = Real.log ((M : ℝ) ^ b) := by
    rw [Real.log_pow, Real.log_pow, hkcast, hk]
  have hpow : (2 : ℝ) ^ k.toNat = (M : ℝ) ^ b :=
    Real.strictMonoOn_log.injOn (by simp only [mem_Ioi]; positivity)
      (by simp only [mem_Ioi]; positivity) hpowlog
  have hnat : (2 : ℕ) ^ k.toNat = M ^ b := by exact_mod_cast hpow
  have hdvd : M ∣ (2 : ℕ) ^ k.toNat := by
    rw [hnat, show b = (b - 1) + 1 by omega, pow_succ]
    exact dvd_mul_left _ _
  obtain ⟨j, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact hnp j he

-- Accumulation points are preserved by both translations by the limiting
-- increment. The integer orbit of any such point is dense.
private lemma dense_of_increments {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [FirstCountableTopology G] [CompactSpace G]
    (f : ℕ → G) (r : G)
    (hstep : Tendsto (fun n => f (n + 1) - f n) atTop (𝓝 r))
    (hdense : DenseRange (fun z : ℤ => z • r)) :
    DenseRange f := by
  let K : Set G := {x | ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ Tendsto (f ∘ s) atTop (𝓝 x)}
  obtain ⟨x, s, hs, hlim⟩ := CompactSpace.tendsto_subseq f
  have hx : x ∈ K := ⟨s, hs.injective.nat_tendsto_atTop, hlim⟩
  have hplus {y : G} (hy : y ∈ K) : y + r ∈ K := by
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨(fun n => t n + 1), (tendsto_add_atTop_nat 1).comp ht, ?_⟩
    have h := hty.add (hstep.comp ht)
    simpa [Function.comp_def, add_sub_cancel] using h
  have hminus {y : G} (hy : y ∈ K) : y - r ∈ K := by
    obtain ⟨t, ht, hty⟩ := hy
    let u := fun n => t n - 1
    have hu : Tendsto u atTop atTop := (tendsto_sub_atTop_nat 1).comp ht
    refine ⟨u, hu, ?_⟩
    apply (hty.sub (hstep.comp hu)).congr'
    filter_upwards [tendsto_atTop.mp ht 1] with n hn
    have he : u n + 1 = t n := by dsimp [u]; omega
    simp [he, sub_sub_cancel]
  have horbit (z : ℤ) : x + z • r ∈ K := by
    induction z using Int.induction_on with
    | zero => simpa using hx
    | succ i ih =>
      simpa only [add_zsmul, one_zsmul, ← add_assoc] using hplus ih
    | pred i ih =>
      simpa only [sub_zsmul, one_zsmul, sub_eq_add_neg, add_zsmul, neg_zsmul, add_assoc]
        using hminus ih
  have htrans : DenseRange (fun z : ℤ => x + z • r) :=
    (show Surjective (fun y : G => x + y) from
      fun y => ⟨y - x, by simp⟩).denseRange.comp hdense (continuous_const.add continuous_id)
  have hK : K ⊆ closure (range f) := by
    rintro y ⟨t, ht, hty⟩
    exact isClosed_closure.mem_of_tendsto hty
      (Eventually.of_forall fun n => subset_closure ⟨t n, rfl⟩)
  have hsub : range (fun z : ℤ => x + z • r) ⊆ closure (range f) := by
    rintro y ⟨z, rfl⟩
    exact hK (horbit z)
  intro y
  exact (isClosed_closure.closure_subset_iff.mpr hsub) (htrans y)

private lemma exists_current_of_mem {M n x : ℕ} (hx : x ∈ terms M n) :
    ∃ k, current M k = x := by
  induction n with
  | zero => exact ⟨0, by simpa [terms, current_zero, eq_comm] using hx⟩
  | succ n ih =>
    rw [terms_succ] at hx
    obtain h | h := List.mem_cons.mp hx
    · exact ⟨n + 1, h.symm⟩
    · exact ih h

private lemma current_hits_ancestor {M x y : ℕ} (h : ancestor x y)
    (hy : ∃ n, current M n = y) : ∃ n, current M n = x := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => exact hy
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    rw [Function.iterate_succ_apply', ← hj]
    exact exists_current_of_mem (up_current_mem M j)

-- The logarithmic image of this interval can only be visited by a term
-- whose repeated rounded halvings reach x.
private lemma ancestor_of_logClass {x y : ℕ} (hx : 1 < x) (hy : 0 < y) {u : ℝ}
    (hu : u ∈ Ioo (Real.log ((x - 1 : ℕ) : ℝ)) (Real.log (x : ℝ)))
    (he : (u : LogCircle) = logClass y) :
    ancestor x y := by
  have hz : ((Real.log (y : ℝ) - u : ℝ) : LogCircle) = 0 := by
    rw [AddCircle.coe_sub, ← logClass, ← he, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  have hx' : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hxsub : 0 < ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < x - 1 by omega)
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have hlog : Real.log ((y : ℝ) / (2 : ℝ) ^ k) = u := by
    rw [Real.log_div hy'.ne' hp.ne', Real.log_zpow, ← zsmul_eq_mul, hk]
    ring
  have hpos : 0 < (y : ℝ) / (2 : ℝ) ^ k := div_pos hy' hp
  have hlo : ((x - 1 : ℕ) : ℝ) < (y : ℝ) / (2 : ℝ) ^ k := by
    apply (Real.log_lt_log_iff hxsub hpos).mp
    rw [hlog]
    exact hu.1
  have hhi : (y : ℝ) / (2 : ℝ) ^ k < (x : ℝ) := by
    apply (Real.log_lt_log_iff hpos hx').mp
    rw [hlog]
    exact hu.2
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast] at hlo hhi
    refine (ancestor_iff (by omega) hy).mpr ⟨j, ?_, ?_⟩
    · have h := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).mp hlo
      rw [mul_comm] at h
      exact_mod_cast h
    · have h := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).mp hhi
      rw [mul_comm] at h
      exact_mod_cast h.le
  · rw [zpow_neg, zpow_natCast, div_inv_eq_mul] at hlo hhi
    have hlo' : x - 1 < y * 2 ^ j := by exact_mod_cast hlo
    have hhi' : y * 2 ^ j < x := by exact_mod_cast hhi
    omega

private lemma current_surjective {M : ℕ} (hM : 1 < M) (hnp : ∀ k : ℕ, M ≠ 2 ^ k)
    {x : ℕ} (hx : 1 ≤ x) : ∃ n, current M n = x := by
  let : Fact (0 < Real.log 2) := ⟨log_two_pos⟩
  rcases eq_or_lt_of_le hx with rfl | hx'
  · exact ⟨0, current_zero M⟩
  have hdense : DenseRange (fun n => logClass (blockValue hM n)) :=
    dense_of_increments _ _ (block_increment_tendsto hM) (dense_rotation hM hnp)
  let U : Set LogCircle := (fun u : ℝ => (u : LogCircle)) ''
    Ioo (Real.log ((x - 1 : ℕ) : ℝ)) (Real.log (x : ℝ))
  have hU : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hne : U.Nonempty := by
    apply Set.Nonempty.image
    apply nonempty_Ioo.mpr
    apply Real.log_lt_log
    · exact_mod_cast (show 0 < x - 1 by omega)
    · exact_mod_cast (show x - 1 < x by omega)
  obtain ⟨n, u, hu, he⟩ := hdense.exists_mem_open hU hne
  exact current_hits_ancestor (ancestor_of_logClass hx' (blockValue_pos hM n) hu he)
    ⟨checkpoint hM n, rfl⟩

private lemma bijective_on_positive {M : ℕ} (hM : 1 < M) (hnp : ∀ k : ℕ, M ≠ 2 ^ k) :
    BijOn (OMA.S_oeis_a268690.seq M) {n : ℕ | 1 ≤ n} {x : ℕ | 1 ≤ x} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (n | n) hn
    · exact (Nat.not_succ_le_zero _ hn).elim
    · rw [seq_succ]
      exact current_pos hM n
  · rintro (i | i) hi (j | j) hj he
    · exact (Nat.not_succ_le_zero _ hi).elim
    · exact (Nat.not_succ_le_zero _ hi).elim
    · exact (Nat.not_succ_le_zero _ hj).elim
    · rw [seq_succ, seq_succ] at he
      exact congrArg Nat.succ (current_injective hM he)
  · intro x hx
    obtain ⟨n, hn⟩ := current_surjective hM hnp hx
    exact ⟨n + 1, Nat.succ_pos _, (seq_succ M n).trans hn⟩

end Proof_S_oeis_a268690

theorem OMA.solution : type_of% @OMA.S_oeis_a268690.main := by
  refine ⟨Proof_S_oeis_a268690.bijective_on_positive (M := 5) (by decide) ?_, fun M =>
    Proof_S_oeis_a268690.bijective_on_positive (M := M)⟩
  intro n
  cases n with
  | zero => decide
  | succ n =>
    rw [pow_succ]
    omega
