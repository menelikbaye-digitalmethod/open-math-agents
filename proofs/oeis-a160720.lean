import OMAStatements.S_oeis_a160720

/-!
Proof of A160720(n) = 1 + 2 * (A159912(n) - n) for n ≥ 1.

Strategy:
1. By invariance under reflections `(x, y) ↦ (-x, y)`, `(x, y) ↦ (x, -y)`, and `(x, y) ↦ (y, x)`,
   together with evenness of `x + y`, no nonzero axis cell ever turns ON.
2. In the first octant `1 ≤ x ≤ y`, the outward condition `dist2 d ≤ dist2 c` leaves only
   `(x - 1, y - 1)` when `x = y`, and `(x - 1, y - 1), (x + 1, y - 1)` when `x < y`.
   Thus row `t` satisfies the Pascal-XOR recurrence across `1 ≤ x ≤ t`, resetting at every
   power of 2 because all submasks of `2^k - 1` below `2^k` are ON and the axis `x = 0` blocks
   expansion. Hence `(t - 2*d, t)` is ON iff `d` is a binary submask of `t - 2^(log₂ t)`.
3. Counting binary submasks of `r` gives `2^wt(r)`, so row `t` contributes `2^wt(t) - 1` cells
   per quadrant, yielding `(on (n + 1)).card = 1 + 4 * sum_{t=1}^n (2^wt(t) - 1)`.
-/

namespace OMAA160720Helpers

open OMA.S_oeis_a160720

/-! ### Part 1: Binary weight `wt` and bitwise `submask` -/

lemma wt_zero : wt 0 = 0 := by simp [wt]

lemma wt_pos {n : ℕ} (hn : 0 < n) : wt n = n % 2 + wt (n / 2) := by
  simp [wt, Nat.digits_of_two_le_of_pos (by omega : 1 < 2) hn]

lemma wt_two_mul (q : ℕ) : wt (2 * q) = wt q := by
  rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq
  · simp [wt_zero]
  · rw [wt_pos (by omega)]
    have h1 : (2 * q) % 2 = 0 := by omega
    have h2 : (2 * q) / 2 = q := by omega
    rw [h1, h2, zero_add]

lemma wt_two_mul_add_one (q : ℕ) : wt (2 * q + 1) = wt q + 1 := by
  rw [wt_pos (by omega)]
  have h1 : (2 * q + 1) % 2 = 1 := by omega
  have h2 : (2 * q + 1) / 2 = q := by omega
  rw [h1, h2, add_comm]

lemma wt_two_pow_add : ∀ k r : ℕ, r < 2 ^ k → wt (2 ^ k + r) = wt r + 1
  | 0, r, hr => by
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp [wt]
  | k + 1, r, hr => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hdiv : r / 2 < 2 ^ k := by omega
    have ih := wt_two_pow_add k (r / 2) hdiv
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
    · have heq1 : 2 ^ (k + 1) + r = 2 * (2 ^ k + r / 2) := by omega
      have heq2 : r = 2 * (r / 2) := by omega
      rw [heq1, wt_two_mul, ih, ← wt_two_mul (r / 2), ← heq2]
    · have heq1 : 2 ^ (k + 1) + r = 2 * (2 ^ k + r / 2) + 1 := by omega
      have heq2 : r = 2 * (r / 2) + 1 := by omega
      rw [heq1, wt_two_mul_add_one, ih]
      conv_rhs => rw [heq2, wt_two_mul_add_one]

def submask (d r : ℕ) : Bool :=
  if d = 0 then true
  else if r = 0 then false
  else decide (d % 2 ≤ r % 2) && submask (d / 2) (r / 2)
termination_by d

@[simp]
lemma submask_zero_left (r : ℕ) : submask 0 r = true := by
  unfold submask; simp

lemma submask_succ_zero (d : ℕ) : submask (d + 1) 0 = false := by
  unfold submask; simp

lemma submask_even_even (e q : ℕ) : submask (2 * e) (2 * q) = submask e q := by
  rcases eq_or_lt_of_le (Nat.zero_le e) with rfl | he
  · simp
  · rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq
    · conv_lhs => unfold submask
      conv_rhs => unfold submask
      simp [show 2 * e ≠ 0 by omega, show e ≠ 0 by omega]
    · have hne1 : 2 * e ≠ 0 := by omega
      have hne2 : 2 * q ≠ 0 := by omega
      have hmod : decide ((2 * e) % 2 ≤ (2 * q) % 2) = true := by simp
      have hdiv1 : (2 * e) / 2 = e := by omega
      have hdiv2 : (2 * q) / 2 = q := by omega
      conv_lhs =>
        unfold submask
        rw [if_neg hne1, if_neg hne2, hmod, hdiv1, hdiv2]
        simp only [Bool.true_and]

lemma submask_odd_even (e q : ℕ) : submask (2 * e + 1) (2 * q) = false := by
  rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq
  · unfold submask; simp
  · unfold submask
    have hne1 : 2 * e + 1 ≠ 0 := by omega
    have hne2 : 2 * q ≠ 0 := by omega
    have hmod : decide ((2 * e + 1) % 2 ≤ (2 * q) % 2) = false := by simp
    rw [if_neg hne1, if_neg hne2, hmod]
    rfl

lemma submask_even_odd (e q : ℕ) : submask (2 * e) (2 * q + 1) = submask e q := by
  rcases eq_or_lt_of_le (Nat.zero_le e) with rfl | he
  · simp
  · have hne1 : 2 * e ≠ 0 := by omega
    have hne2 : 2 * q + 1 ≠ 0 := by omega
    have hmod : decide ((2 * e) % 2 ≤ (2 * q + 1) % 2) = true := by simp
    have hdiv1 : (2 * e) / 2 = e := by omega
    have hdiv2 : (2 * q + 1) / 2 = q := by omega
    conv_lhs =>
      unfold submask
      rw [if_neg hne1, if_neg hne2, hmod, hdiv1, hdiv2]
      simp only [Bool.true_and]

lemma submask_odd_odd (e q : ℕ) : submask (2 * e + 1) (2 * q + 1) = submask e q := by
  have hne1 : 2 * e + 1 ≠ 0 := by omega
  have hne2 : 2 * q + 1 ≠ 0 := by omega
  have hmod : decide ((2 * e + 1) % 2 ≤ (2 * q + 1) % 2) = true := by simp
  have hdiv1 : (2 * e + 1) / 2 = e := by omega
  have hdiv2 : (2 * q + 1) / 2 = q := by omega
  conv_lhs =>
    unfold submask
    rw [if_neg hne1, if_neg hne2, hmod, hdiv1, hdiv2]
    simp only [Bool.true_and]

lemma le_of_submask : ∀ d r : ℕ, submask d r = true → d ≤ r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro r h
    rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
    · omega
    · unfold submask at h
      have hd0 : d ≠ 0 := by omega
      simp only [hd0, ↓reduceIte] at h
      by_cases hr0 : r = 0
      · simp [hr0] at h
      · simp only [hr0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        have hlt : d / 2 < d := Nat.div_lt_self hd (by omega)
        have hdiv := ih (d / 2) hlt (r / 2) h.2
        omega

lemma submask_succ : ∀ r d : ℕ, 1 ≤ d →
    submask d (r + 1) = xor (submask d r) (submask (d - 1) r) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro d hd
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1 <;>
    rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
    · have hr : r = 2 * (r / 2) := by omega
      have hd_eq : d = 2 * (d / 2) := by omega
      have hd_pos : 1 ≤ d / 2 := by omega
      have hd_sub : d - 1 = 2 * (d / 2 - 1) + 1 := by omega
      rw [hr, hd_eq, show 2 * (r / 2) + 1 = 2 * (r / 2) + 1 from rfl,
          submask_even_odd, submask_even_even]
      have : 2 * (d / 2) - 1 = 2 * (d / 2 - 1) + 1 := by omega
      rw [this, submask_odd_even]
      simp
    · have hr : r = 2 * (r / 2) := by omega
      have hd_eq : d = 2 * (d / 2) + 1 := by omega
      rw [hr, hd_eq, show 2 * (d / 2) + 1 - 1 = 2 * (d / 2) from by omega,
          submask_odd_odd, submask_odd_even, submask_even_even]
      simp
    · have hr : r = 2 * (r / 2) + 1 := by omega
      have hd_eq : d = 2 * (d / 2) := by omega
      have hd_pos : 1 ≤ d / 2 := by omega
      have hlt : r / 2 < r := by omega
      have ih' := ih (r / 2) hlt (d / 2) hd_pos
      rw [hr, hd_eq, show 2 * (r / 2) + 1 + 1 = 2 * (r / 2 + 1) from by omega,
          submask_even_even, submask_even_odd]
      have : 2 * (d / 2) - 1 = 2 * (d / 2 - 1) + 1 := by omega
      rw [this, submask_odd_odd, ih']
    · have hr : r = 2 * (r / 2) + 1 := by omega
      have hd_eq : d = 2 * (d / 2) + 1 := by omega
      rw [hr, hd_eq, show 2 * (r / 2) + 1 + 1 = 2 * (r / 2 + 1) from by omega,
          show 2 * (d / 2) + 1 - 1 = 2 * (d / 2) from by omega,
          submask_odd_even, submask_odd_odd, submask_even_odd, Bool.xor_self]

lemma submask_pow_sub_one : ∀ k d : ℕ, d < 2 ^ k → submask d (2 ^ k - 1) = true
  | 0, d, hd => by
    have : d = 0 := by simpa using hd
    subst this
    simp
  | k + 1, d, hd => by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsub : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hdiv : d / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have ih := submask_pow_sub_one k (d / 2) hdiv
    rw [hsub]
    rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
    · rw [show d = 2 * (d / 2) from by omega, submask_even_odd, ih]
    · rw [show d = 2 * (d / 2) + 1 from by omega, submask_odd_odd, ih]

lemma card_submask : ∀ r : ℕ,
    ((Finset.range (r + 1)).filter (fun d => submask d r = true)).card = 2 ^ wt r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr
    · rw [wt_zero, pow_zero, Finset.range_one, Finset.filter_singleton, if_pos (submask_zero_left 0),
          Finset.card_singleton]
    · set q := r / 2 with hq_def
      have hq_lt : q < r := Nat.div_lt_self hr (by omega)
      have ihq := ih q hq_lt
      let Fq := (Finset.range (q + 1)).filter (fun e => submask e q = true)
      rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
      · have hr_eq : r = 2 * q := by omega
        have hset : (Finset.range (r + 1)).filter (fun d => submask d r = true) =
            Fq.image (fun e => 2 * e) := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Fq]
          constructor
          · rintro ⟨hd_lt, hsub⟩
            rw [hr_eq] at hsub
            rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
            · refine ⟨d / 2, ⟨by omega, ?_⟩, by omega⟩
              rwa [show d = 2 * (d / 2) from by omega, submask_even_even] at hsub
            · rw [show d = 2 * (d / 2) + 1 from by omega, submask_odd_even] at hsub
              simp at hsub
          · rintro ⟨e, ⟨he_lt, hsub⟩, rfl⟩
            exact ⟨by omega, by rw [hr_eq, submask_even_even]; exact hsub⟩
        rw [hset, Finset.card_image_of_injective _ (fun a b hab => by omega), ihq, hr_eq,
            wt_two_mul]
      · have hr_eq : r = 2 * q + 1 := by omega
        have hset : (Finset.range (r + 1)).filter (fun d => submask d r = true) =
            Fq.image (fun e => 2 * e) ∪ Fq.image (fun e => 2 * e + 1) := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image, Fq]
          constructor
          · rintro ⟨hd_lt, hsub⟩
            rw [hr_eq] at hsub
            rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
            · left
              refine ⟨d / 2, ⟨by omega, ?_⟩, by omega⟩
              rwa [show d = 2 * (d / 2) from by omega, submask_even_odd] at hsub
            · right
              refine ⟨d / 2, ⟨by omega, ?_⟩, by omega⟩
              rwa [show d = 2 * (d / 2) + 1 from by omega, submask_odd_odd] at hsub
          · rintro (⟨e, ⟨he_lt, hsub⟩, rfl⟩ | ⟨e, ⟨he_lt, hsub⟩, rfl⟩)
            · exact ⟨by omega, by rw [hr_eq, submask_even_odd]; exact hsub⟩
            · exact ⟨by omega, by rw [hr_eq, submask_odd_odd]; exact hsub⟩
        have hdisj : Disjoint (Fq.image (fun e => 2 * e)) (Fq.image (fun e => 2 * e + 1)) := by
          rw [Finset.disjoint_left]
          intro d h1 h2
          simp only [Finset.mem_image] at h1 h2
          rcases h1 with ⟨a, _, rfl⟩
          rcases h2 with ⟨b, _, hab⟩
          omega
        rw [hset, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun a b hab => by omega),
            Finset.card_image_of_injective _ (fun a b hab => by omega),
            ihq, hr_eq, wt_two_mul_add_one, pow_succ]
        ring

/-! ### Part 2: Row submask predicate `B` -/

def B (t d : ℕ) : Bool :=
  if t = 0 then false else submask d (t - 2 ^ Nat.log 2 t)

lemma B_zero_right {t : ℕ} (ht : 1 ≤ t) : B t 0 = true := by
  simp [B, show t ≠ 0 by omega]

lemma B_lt_of_true {t d : ℕ} (h : B t d = true) : 1 ≤ t ∧ 2 * d < t := by
  unfold B at h
  by_cases ht0 : t = 0
  · simp [ht0] at h
  · simp only [ht0, ↓reduceIte] at h
    have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
    have hlog_le : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 ht0
    have hlt_pow : t < 2 ^ (Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) t
    have hpow2 : 2 ^ (Nat.log 2 t + 1) = 2 * 2 ^ Nat.log 2 t := by ring
    have hd_le : d ≤ t - 2 ^ Nat.log 2 t := le_of_submask _ _ h
    omega

lemma B_succ_xor {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) (h2 : 2 * d < t + 1) :
    B (t + 1) d = xor (B t d) (B t (d - 1)) := by
  set k := Nat.log 2 t
  have ht0 : t ≠ 0 := by omega
  have hlog_le : 2 ^ k ≤ t := Nat.pow_log_le_self 2 ht0
  have hlt_pow : t < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) t
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hBt : B t d = submask d (t - 2 ^ k) := by simp [B, ht0, k]
  have hBt1 : B t (d - 1) = submask (d - 1) (t - 2 ^ k) := by simp [B, ht0, k]
  rw [hBt, hBt1]
  by_cases hcross : t + 1 < 2 ^ (k + 1)
  · have hlog_succ : Nat.log 2 (t + 1) = k := by
      rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
      exact ⟨by omega, hcross⟩
    have hB_succ : B (t + 1) d = submask d ((t - 2 ^ k) + 1) := by
      simp [B, hlog_succ]
      congr 1
      omega
    rw [hB_succ, submask_succ _ _ hd]
  · have ht_eq : t + 1 = 2 ^ (k + 1) := by omega
    have hB_succ : B (t + 1) d = false := by
      rw [ht_eq]
      unfold B
      rw [if_neg (pow_ne_zero _ (by omega)), Nat.log_pow (by omega : 1 < 2), Nat.sub_self]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
      exact submask_succ_zero d'
    have hr_eq : t - 2 ^ k = 2 ^ k - 1 := by omega
    have hd_lt : d < 2 ^ k := by omega
    have hd1_lt : d - 1 < 2 ^ k := by omega
    rw [hB_succ, hr_eq, submask_pow_sub_one k d hd_lt, submask_pow_sub_one k (d - 1) hd1_lt]
    rfl

/-! ### Part 3: Cellular automaton symmetries and invariants -/

def rx (c : ℤ × ℤ) : ℤ × ℤ := (-c.1, c.2)
def ry (c : ℤ × ℤ) : ℤ × ℤ := (c.1, -c.2)
def sw (c : ℤ × ℤ) : ℤ × ℤ := (c.2, c.1)

lemma nbrs_symm {c d : ℤ × ℤ} : d ∈ nbrs c ↔ c ∈ nbrs d := by
  simp only [nbrs, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  omega

lemma rx_invol (c : ℤ × ℤ) : rx (rx c) = c := by simp [rx]
lemma ry_invol (c : ℤ × ℤ) : ry (ry c) = c := by simp [ry]
lemma sw_invol (c : ℤ × ℤ) : sw (sw c) = c := by simp [sw]

lemma rx_dist2 (c : ℤ × ℤ) : dist2 (rx c) = dist2 c := by simp [rx, dist2]
lemma ry_dist2 (c : ℤ × ℤ) : dist2 (ry c) = dist2 c := by simp [ry, dist2]
lemma sw_dist2 (c : ℤ × ℤ) : dist2 (sw c) = dist2 c := by simp [sw, dist2]; ring

lemma rx_nbrs (c : ℤ × ℤ) : (nbrs c).image rx = nbrs (rx c) := by
  ext d
  simp only [nbrs, rx, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨e, he, h1, h2⟩; omega
  · rintro he; exact ⟨(-d.1, d.2), by omega, by omega, by omega⟩

lemma ry_nbrs (c : ℤ × ℤ) : (nbrs c).image ry = nbrs (ry c) := by
  ext d
  simp only [nbrs, ry, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨e, he, h1, h2⟩; omega
  · rintro he; exact ⟨(d.1, -d.2), by omega, by omega, by omega⟩

lemma sw_nbrs (c : ℤ × ℤ) : (nbrs c).image sw = nbrs (sw c) := by
  ext d
  simp only [nbrs, sw, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨e, he, h1, h2⟩; omega
  · rintro he; exact ⟨(d.2, d.1), by omega, by omega, by omega⟩

lemma mem_nbrs_iff (c d : ℤ × ℤ) :
    d ∈ nbrs c ↔ d = (c.1 + 1, c.2 + 1) ∨ d = (c.1 + 1, c.2 - 1) ∨
      d = (c.1 - 1, c.2 + 1) ∨ d = (c.1 - 1, c.2 - 1) := by
  simp [nbrs]

lemma symm_step (f : ℤ × ℤ → ℤ × ℤ)
    (hinvol : ∀ c, f (f c) = c)
    (hnbrs : ∀ c, (nbrs c).image f = nbrs (f c))
    (hdist : ∀ c, dist2 (f c) = dist2 c)
    (S : Finset (ℤ × ℤ)) (hS : ∀ c, f c ∈ S ↔ c ∈ S) :
    ∀ c, f c ∈ step S ↔ c ∈ step S := by
  have finj : Function.Injective f := fun a b hab => by
    have := congrArg f hab
    simpa [hinvol] using this
  have haux : ∀ c,
      ((nbrs (f c)).filter (fun d => dist2 d ≤ dist2 (f c) ∧ d ∈ S)).card =
      ((nbrs c).filter (fun d => dist2 d ≤ dist2 c ∧ d ∈ S)).card := by
    intro c
    have himg : (nbrs (f c)).filter (fun d => dist2 d ≤ dist2 (f c) ∧ d ∈ S) =
        ((nbrs c).filter (fun d => dist2 d ≤ dist2 c ∧ d ∈ S)).image f := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_image, ← hnbrs c]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hle, heS⟩
        exact ⟨e, ⟨he, by simpa [hdist] using hle, (hS e).mp heS⟩, rfl⟩
      · rintro ⟨e, ⟨he, hle, heS⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, by simpa [hdist] using hle, (hS e).mpr heS⟩
    rw [himg, Finset.card_image_of_injective _ finj]
  intro c
  simp only [step, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
  have hbi : (∃ d ∈ S, f c ∈ nbrs d) ↔ (∃ d ∈ S, c ∈ nbrs d) := by
    constructor
    · rintro ⟨d, hd, hmem⟩
      refine ⟨f d, (hS d).mpr hd, ?_⟩
      rw [nbrs_symm] at hmem ⊢
      have := Finset.mem_image_of_mem f hmem
      rwa [hnbrs (f c), hinvol] at this
    · rintro ⟨d, hd, hmem⟩
      refine ⟨f d, (hS d).mpr hd, ?_⟩
      rw [nbrs_symm] at hmem ⊢
      have := Finset.mem_image_of_mem f hmem
      rwa [hnbrs c] at this
  rw [hS c, hbi, haux c]

lemma on_symm_rx : ∀ n c, rx c ∈ on n ↔ c ∈ on n
  | 0, _ => by simp [on]
  | 1, c => by simp [on, rx, Prod.ext_iff]
  | k + 2, c => symm_step rx rx_invol rx_nbrs rx_dist2 (on (k + 1)) (on_symm_rx (k + 1)) c

lemma on_symm_ry : ∀ n c, ry c ∈ on n ↔ c ∈ on n
  | 0, _ => by simp [on]
  | 1, c => by simp [on, ry, Prod.ext_iff]
  | k + 2, c => symm_step ry ry_invol ry_nbrs ry_dist2 (on (k + 1)) (on_symm_ry (k + 1)) c

lemma on_symm_sw : ∀ n c, sw c ∈ on n ↔ c ∈ on n
  | 0, _ => by simp [on]
  | 1, c => by simp [on, sw, Prod.ext_iff]; omega
  | k + 2, c => symm_step sw sw_invol sw_nbrs sw_dist2 (on (k + 1)) (on_symm_sw (k + 1)) c

lemma on_origin : ∀ n, 1 ≤ n → (0, 0) ∈ on n
  | 0, h => by omega
  | 1, _ => by simp [on]
  | k + 2, _ => by
    simp only [on, step, Finset.mem_union]
    exact Or.inl (on_origin (k + 1) (by omega))

lemma on_no_axis : ∀ n c, c ∈ on n → c.1 = 0 ∨ c.2 = 0 → c = (0, 0)
  | 0, c, hc, _ => by simp [on] at hc
  | 1, c, hc, _ => by simpa [on] using hc
  | k + 2, c, hc, hax => by
    simp only [on, step, Finset.mem_union, Finset.mem_filter] at hc
    rcases hc with hc | ⟨_, hcard⟩
    · exact on_no_axis (k + 1) c hc hax
    · obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard
      have hd_mem : d ∈ (nbrs c).filter (fun d => dist2 d ≤ dist2 c ∧ d ∈ on (k + 1)) := by
        rw [hd_eq]; simp
      simp only [Finset.mem_filter] at hd_mem
      rcases hax with hx0 | hy0
      · have hrxc : rx c = c := by simp [rx, Prod.ext_iff, hx0]
        have hrxd : rx d ∈ (nbrs c).filter (fun d => dist2 d ≤ dist2 c ∧ d ∈ on (k + 1)) := by
          simp only [Finset.mem_filter]
          refine ⟨?_, ?_, (on_symm_rx (k + 1) d).mpr hd_mem.2.2⟩
          · have := Finset.mem_image_of_mem rx hd_mem.1
            rwa [rx_nbrs c, hrxc] at this
          · simpa [rx_dist2, hrxc] using hd_mem.2.1
        rw [hd_eq, Finset.mem_singleton] at hrxd
        have hd1 : d.1 = 0 := by
          have := congrArg Prod.fst hrxd
          simp only [rx] at this
          omega
        have hnbr := hd_mem.1
        simp only [nbrs, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hnbr
        omega
      · have hryc : ry c = c := by simp [ry, Prod.ext_iff, hy0]
        have hryd : ry d ∈ (nbrs c).filter (fun d => dist2 d ≤ dist2 c ∧ d ∈ on (k + 1)) := by
          simp only [Finset.mem_filter]
          refine ⟨?_, ?_, (on_symm_ry (k + 1) d).mpr hd_mem.2.2⟩
          · have := Finset.mem_image_of_mem ry hd_mem.1
            rwa [ry_nbrs c, hryc] at this
          · simpa [ry_dist2, hryc] using hd_mem.2.1
        rw [hd_eq, Finset.mem_singleton] at hryd
        have hd2 : d.2 = 0 := by
          have := congrArg Prod.snd hryd
          simp only [ry] at this
          omega
        have hnbr := hd_mem.1
        simp only [nbrs, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hnbr
        omega

lemma on_even_sum : ∀ n c, c ∈ on n → (c.1 + c.2) % 2 = 0
  | 0, c, hc => by simp [on] at hc
  | 1, c, hc => by
    simp only [on, Finset.mem_singleton] at hc
    subst hc; simp
  | k + 2, c, hc => by
    simp only [on, step, Finset.mem_union, Finset.mem_filter] at hc
    rcases hc with hc | ⟨_, hcard⟩
    · exact on_even_sum (k + 1) c hc
    · have hne : ((nbrs c).filter (fun d => dist2 d ≤ dist2 c ∧ d ∈ on (k + 1))).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨d, hd⟩ := hne
      simp only [Finset.mem_filter] at hd
      have hdeven := on_even_sum (k + 1) d hd.2.2
      have hnbr := hd.1
      simp only [nbrs, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hnbr
      omega

/-! ### Part 4: Exact membership specification `inSpec` -/

def inFirstOctant (n x y : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ y ∧ y ≤ n ∧ (y - x) % 2 = 0 ∧ B y ((y - x) / 2) = true

def inSpec (n : ℕ) (c : ℤ × ℤ) : Prop :=
  c = (0, 0) ∨ (c.1 ≠ 0 ∧ c.2 ≠ 0 ∧ inFirstOctant n (min c.1.natAbs c.2.natAbs) (max c.1.natAbs c.2.natAbs))

lemma inSpec_rx (n : ℕ) (c : ℤ × ℤ) : inSpec n (rx c) ↔ inSpec n c := by
  simp [inSpec, rx, Prod.ext_iff]

lemma inSpec_ry (n : ℕ) (c : ℤ × ℤ) : inSpec n (ry c) ↔ inSpec n c := by
  simp [inSpec, ry, Prod.ext_iff]

lemma inSpec_sw (n : ℕ) (c : ℤ × ℤ) : inSpec n (sw c) ↔ inSpec n c := by
  simp only [inSpec, sw, Prod.ext_iff, min_comm, max_comm]
  tauto

lemma fold_to_first_octant (P : ℤ × ℤ → Prop)
    (h1 : ∀ c, P (rx c) ↔ P c)
    (h2 : ∀ c, P (ry c) ↔ P c)
    (h3 : ∀ c, P (sw c) ↔ P c)
    (Q : ℤ × ℤ → Prop)
    (q1 : ∀ c, Q (rx c) ↔ Q c)
    (q2 : ∀ c, Q (ry c) ↔ Q c)
    (q3 : ∀ c, Q (sw c) ↔ Q c)
    (hax : ∀ c, c.1 = 0 ∨ c.2 = 0 → (P c ↔ Q c))
    (hoct : ∀ x y : ℕ, 1 ≤ x → x ≤ y → (P (x, y) ↔ Q (x, y))) :
    ∀ c, P c ↔ Q c := by
  intro c
  rcases c with ⟨a, b⟩
  by_cases ha0 : a = 0
  · exact hax (a, b) (Or.inl ha0)
  by_cases hb0 : b = 0
  · exact hax (a, b) (Or.inr hb0)
  have abs_equiv : ∀ x y : ℤ, P (x, y) ↔ P (|x|, |y|) := by
    intro x y
    have hx : P (x, y) ↔ P (|x|, y) := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact (h1 (x, y)).symm
    have hy : P (|x|, y) ↔ P (|x|, |y|) := by
      rcases le_or_gt 0 y with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact (h2 (|x|, y)).symm
    exact hx.trans hy
  have q_abs_equiv : ∀ x y : ℤ, Q (x, y) ↔ Q (|x|, |y|) := by
    intro x y
    have hx : Q (x, y) ↔ Q (|x|, y) := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact (q1 (x, y)).symm
    have hy : Q (|x|, y) ↔ Q (|x|, |y|) := by
      rcases le_or_gt 0 y with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact (q2 (|x|, y)).symm
    exact hx.trans hy
  rw [abs_equiv a b, q_abs_equiv a b]
  have ha_pos : 1 ≤ a.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha0)
  have hb_pos : 1 ≤ b.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hb0)
  have ha_coe : |a| = (a.natAbs : ℤ) := by
    rcases le_or_gt 0 a with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;> omega
  have hb_coe : |b| = (b.natAbs : ℤ) := by
    rcases le_or_gt 0 b with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;> omega
  rw [ha_coe, hb_coe]
  rcases le_or_gt a.natAbs b.natAbs with hab | hba
  · exact hoct a.natAbs b.natAbs ha_pos hab
  · rw [← h3 ((a.natAbs : ℤ), (b.natAbs : ℤ)), ← q3 ((a.natAbs : ℤ), (b.natAbs : ℤ))]
    exact hoct b.natAbs a.natAbs hb_pos (le_of_lt hba)

lemma on_two_eq : on 2 = {(0, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)} := by
  decide

lemma mem_step_iff (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ) :
    c ∈ step S ↔ c ∈ S ∨
      (c ∈ S.biUnion nbrs ∧ ((nbrs c).filter (fun d => dist2 d ≤ dist2 c ∧ d ∈ S)).card = 1) := by
  simp [step]

lemma on_step_diag (n : ℕ) (ih : ∀ c, c ∈ on (n + 2) ↔ inSpec (n + 1) c)
    (x : ℕ) (hx : 1 ≤ x) :
    ((x : ℤ), (x : ℤ)) ∈ on (n + 3) ↔ inFirstOctant (n + 2) x x := by
  have hx_ne : (x : ℤ) ≠ 0 := by omega
  have h_prev : ((x : ℤ), (x : ℤ)) ∈ on (n + 2) ↔ inFirstOctant (n + 1) x x := by
    rw [ih ((x : ℤ), (x : ℤ))]
    simp only [inSpec, Prod.ext_iff, hx_ne, false_and, false_or, ne_eq, not_false_eq_true,
               true_and, Int.natAbs_natCast, min_self, max_self]
  change ((x : ℤ), (x : ℤ)) ∈ step (on (n + 2)) ↔ _
  rw [mem_step_iff]
  by_cases hle : x ≤ n + 1
  · have hmem : ((x : ℤ), (x : ℤ)) ∈ on (n + 2) := by
      rw [h_prev]
      refine ⟨hx, le_rfl, hle, by simp, ?_⟩
      simpa using B_zero_right hx
    have hrhs : inFirstOctant (n + 2) x x := by
      refine ⟨hx, le_rfl, by omega, by simp, ?_⟩
      simpa using B_zero_right hx
    simp only [hmem, hrhs, true_or]
  · have hnot : ((x : ℤ), (x : ℤ)) ∉ on (n + 2) := by
      rw [h_prev]; rintro ⟨_, _, h1, _⟩; omega
    have hx2 : 2 ≤ x := by omega
    let d1 : ℤ × ℤ := (((x - 1 : ℕ) : ℤ), ((x - 1 : ℕ) : ℤ))
    have hd1_eq : d1 = ((x : ℤ) - 1, (x : ℤ) - 1) := by simp [d1, Prod.ext_iff]; omega
    have hx_z : (1 : ℤ) ≤ x := by omega
    have hfilt : (nbrs ((x : ℤ), (x : ℤ))).filter
        (fun d => dist2 d ≤ dist2 ((x : ℤ), (x : ℤ)) ∧ d ∈ on (n + 2)) =
        if d1 ∈ on (n + 2) then {d1} else ∅ := by
      ext d
      rw [Finset.mem_filter, mem_nbrs_iff]
      split_ifs with hd1
      · rw [Finset.mem_singleton]
        constructor
        · rintro ⟨hmem, hdist, _⟩
          simp only [dist2] at hdist
          rcases hmem with rfl | rfl | rfl | rfl <;>
            first | nlinarith | (rw [hd1_eq])
        · rintro rfl
          refine ⟨Or.inr (Or.inr (Or.inr hd1_eq)), ?_, hd1⟩
          rw [hd1_eq]; simp only [dist2]; nlinarith
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨hmem, hdist, hd⟩
        simp only [dist2] at hdist
        rcases hmem with rfl | rfl | rfl | rfl
        · nlinarith
        · nlinarith
        · nlinarith
        · rw [← hd1_eq] at hd; exact hd1 hd
    have hd1_mem : d1 ∈ on (n + 2) ↔ x - 1 ≤ n + 1 := by
      have hd1_ne : ((x - 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [ih d1]
      simp only [inSpec, d1, Prod.ext_iff, hd1_ne, false_and, false_or, ne_eq, not_false_eq_true,
                 true_and, Int.natAbs_natCast, min_self, max_self, inFirstOctant]
      constructor
      · rintro ⟨_, _, hle1, _⟩; exact hle1
      · intro hle1
        refine ⟨by omega, le_rfl, hle1, by simp, ?_⟩
        simpa using B_zero_right (show 1 ≤ x - 1 by omega)
    by_cases hx_eq : x = n + 2
    · have hd1_in : d1 ∈ on (n + 2) := hd1_mem.mpr (by omega)
      rw [hfilt, if_pos hd1_in, Finset.card_singleton]
      have hbi : ((x : ℤ), (x : ℤ)) ∈ (on (n + 2)).biUnion nbrs := by
        rw [Finset.mem_biUnion]
        exact ⟨d1, hd1_in, nbrs_symm.mp (mem_nbrs_iff _ _ |>.mpr (Or.inr (Or.inr (Or.inr hd1_eq))))⟩
      have hrhs : inFirstOctant (n + 2) x x := by
        refine ⟨hx, le_rfl, by omega, by simp, ?_⟩
        simpa using B_zero_right hx
      simp only [hnot, hbi, hrhs, false_or, true_and]
    · have hd1_out : d1 ∉ on (n + 2) := by rw [hd1_mem]; omega
      rw [hfilt, if_neg hd1_out, Finset.card_empty]
      have hrhs : ¬ inFirstOctant (n + 2) x x := by rintro ⟨_, _, h1, _⟩; omega
      simp only [hnot, hrhs, false_or, iff_false, not_and]
      intro _; decide

lemma on_step_even (n : ℕ) (ih : ∀ c, c ∈ on (n + 2) ↔ inSpec (n + 1) c)
    (x y : ℕ) (hx : 1 ≤ x) (hx_lt_y : x < y) (hpar0 : (y - x) % 2 = 0) :
    ((x : ℤ), (y : ℤ)) ∈ on (n + 3) ↔ inFirstOctant (n + 2) x y := by
  have hx_ne : (x : ℤ) ≠ 0 := by omega
  have hy_ne : (y : ℤ) ≠ 0 := by omega
  have hxy : x ≤ y := le_of_lt hx_lt_y
  have h_prev : ((x : ℤ), (y : ℤ)) ∈ on (n + 2) ↔ inFirstOctant (n + 1) x y := by
    rw [ih ((x : ℤ), (y : ℤ))]
    simp only [inSpec, Prod.ext_iff, hx_ne, hy_ne, false_and, false_or, ne_eq, not_false_eq_true,
               true_and, Int.natAbs_natCast, min_eq_left hxy, max_eq_right hxy]
  change ((x : ℤ), (y : ℤ)) ∈ step (on (n + 2)) ↔ _
  rw [mem_step_iff]
  have hy2 : 2 ≤ y := by omega
  have hxy2 : x + 2 ≤ y := by omega
  let d := (y - x) / 2
  have hd1_pos : 1 ≤ d := by omega
  have hyx_eq : y - x = 2 * d := by omega
  have h2d_lt : 2 * d < y := by omega
  let p1 : ℤ × ℤ := (((x - 1 : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ))
  let p2 : ℤ × ℤ := (((x + 1 : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ))
  have hx_z : (1 : ℤ) ≤ x := by omega
  have hy_z : (x : ℤ) + 2 ≤ y := by omega
  have hp1_eq : p1 = ((x : ℤ) - 1, (y : ℤ) - 1) := by simp [p1, Prod.ext_iff]; omega
  have hp2_eq : p2 = ((x : ℤ) + 1, (y : ℤ) - 1) := by simp [p2, Prod.ext_iff]; omega
  have hp1_ne_p2 : p1 ≠ p2 := by simp [p1, p2, Prod.ext_iff]; omega
  have hp1_nbr : p1 ∈ nbrs ((x : ℤ), (y : ℤ)) :=
    (mem_nbrs_iff _ _).mpr (Or.inr (Or.inr (Or.inr hp1_eq)))
  have hp2_nbr : p2 ∈ nbrs ((x : ℤ), (y : ℤ)) :=
    (mem_nbrs_iff _ _).mpr (Or.inr (Or.inl hp2_eq))
  have hp1_dist : dist2 p1 ≤ dist2 ((x : ℤ), (y : ℤ)) := by
    rw [hp1_eq]; simp only [dist2]; nlinarith
  have hp2_dist : dist2 p2 ≤ dist2 ((x : ℤ), (y : ℤ)) := by
    rw [hp2_eq]; simp only [dist2]; nlinarith
  have hfilt_eq : (nbrs ((x : ℤ), (y : ℤ))).filter
      (fun q => dist2 q ≤ dist2 ((x : ℤ), (y : ℤ)) ∧ q ∈ on (n + 2)) =
      ({p1, p2} : Finset (ℤ × ℤ)).filter (fun q => q ∈ on (n + 2)) := by
    ext q
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq_nbr, hq_dist, hq_on⟩
      rw [mem_nbrs_iff] at hq_nbr
      simp only [dist2] at hq_dist
      rcases hq_nbr with rfl | rfl | rfl | rfl
      · nlinarith
      · exact ⟨Or.inr hp2_eq.symm, hq_on⟩
      · nlinarith
      · exact ⟨Or.inl hp1_eq.symm, hq_on⟩
    · rintro ⟨rfl | rfl, hq_on⟩
      · exact ⟨hp1_nbr, hp1_dist, hq_on⟩
      · exact ⟨hp2_nbr, hp2_dist, hq_on⟩
  by_cases hy_gt : n + 2 < y
  · have hp1_out : p1 ∉ on (n + 2) := by
      intro hp1
      rw [ih p1] at hp1
      simp only [inSpec, inFirstOctant, p1, Prod.ext_iff, Int.natAbs_natCast] at hp1
      rcases hp1 with ⟨_, h0⟩ | ⟨_, _, _, _, hmax_le, _⟩
      · omega
      · have : y - 1 ≤ max (x - 1) (y - 1) := le_max_right _ _
        omega
    have hp2_out : p2 ∉ on (n + 2) := by
      intro hp2
      rw [ih p2] at hp2
      simp only [inSpec, inFirstOctant, p2, Prod.ext_iff, Int.natAbs_natCast] at hp2
      rcases hp2 with ⟨_, h0⟩ | ⟨_, _, _, _, hmax_le, _⟩
      · omega
      · have : y - 1 ≤ max (x + 1) (y - 1) := le_max_right _ _
        omega
    have hnot : ((x : ℤ), (y : ℤ)) ∉ on (n + 2) := by
      rw [h_prev]; rintro ⟨_, _, h1, _⟩; omega
    have hfilt_empty : (nbrs ((x : ℤ), (y : ℤ))).filter
        (fun q => dist2 q ≤ dist2 ((x : ℤ), (y : ℤ)) ∧ q ∈ on (n + 2)) = ∅ := by
      rw [hfilt_eq, Finset.filter_eq_empty_iff]
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hrhs : ¬ inFirstOctant (n + 2) x y := by rintro ⟨_, _, h1, _⟩; omega
    rw [hfilt_empty, Finset.card_empty]
    simp only [hnot, hrhs, false_or, iff_false, not_and]
    intro _; decide
  · have hy_le : y ≤ n + 2 := by omega
    have hp1_iff : p1 ∈ on (n + 2) ↔ B (y - 1) d = true := by
      by_cases hx1 : x = 1
      · have hp1_out : p1 ∉ on (n + 2) := by
          intro hmem
          have := on_no_axis (n + 2) p1 hmem (Or.inl (by simp [p1, hx1]))
          simp [p1] at this
          omega
        have hB_false : B (y - 1) d = false := by
          by_contra htrue
          have htrue' : B (y - 1) d = true := by cases h : B (y - 1) d <;> simp_all
          have ⟨_, hlt⟩ := B_lt_of_true htrue'
          omega
        simp only [hp1_out, hB_false, Bool.false_eq_true]
      · have hx1' : 1 ≤ x - 1 := by omega
        have hp1_ne1 : ((x - 1 : ℕ) : ℤ) ≠ 0 := by omega
        have hp1_ne2 : ((y - 1 : ℕ) : ℤ) ≠ 0 := by omega
        rw [ih p1]
        simp only [inSpec, p1, Prod.ext_iff, hp1_ne1, hp1_ne2, false_and, false_or, ne_eq,
                   not_false_eq_true, true_and, Int.natAbs_natCast,
                   min_eq_left (show x - 1 ≤ y - 1 by omega),
                   max_eq_right (show x - 1 ≤ y - 1 by omega), inFirstOctant]
        have hpar1' : ((y - 1) - (x - 1)) % 2 = 0 := by omega
        have hdiv1' : ((y - 1) - (x - 1)) / 2 = d := by omega
        have hle1 : y - 1 ≤ n + 1 := by omega
        simp only [hx1', show x - 1 ≤ y - 1 by omega, hle1, hpar1', hdiv1', true_and]
    have hp2_iff : p2 ∈ on (n + 2) ↔ B (y - 1) (d - 1) = true := by
      have hp2_ne1 : ((x + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hp2_ne2 : ((y - 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [ih p2]
      simp only [inSpec, p2, Prod.ext_iff, hp2_ne1, hp2_ne2, false_and, false_or, ne_eq,
                 not_false_eq_true, true_and, Int.natAbs_natCast,
                 min_eq_left (show x + 1 ≤ y - 1 by omega),
                 max_eq_right (show x + 1 ≤ y - 1 by omega), inFirstOctant]
      have hpar2' : ((y - 1) - (x + 1)) % 2 = 0 := by omega
      have hdiv2' : ((y - 1) - (x + 1)) / 2 = d - 1 := by omega
      have hle2 : y - 1 ≤ n + 1 := by omega
      simp only [show 1 ≤ x + 1 by omega, show x + 1 ≤ y - 1 by omega, hle2, hpar2', hdiv2', true_and]
    have hcard_iff : ((nbrs ((x : ℤ), (y : ℤ))).filter
        (fun q => dist2 q ≤ dist2 ((x : ℤ), (y : ℤ)) ∧ q ∈ on (n + 2))).card = 1 ↔
        B y d = true := by
      rw [hfilt_eq]
      have hxor := B_succ_xor (show 1 ≤ y - 1 by omega) hd1_pos (show 2 * d < (y - 1) + 1 by omega)
      rw [show (y - 1) + 1 = y from by omega] at hxor
      by_cases hb1 : B (y - 1) d = true <;> by_cases hb2 : B (y - 1) (d - 1) = true
      · have hp1m : p1 ∈ on (n + 2) := hp1_iff.mpr hb1
        have hp2m : p2 ∈ on (n + 2) := hp2_iff.mpr hb2
        have hpair : ({p1, p2} : Finset (ℤ × ℤ)).filter (fun q => q ∈ on (n + 2)) = {p1, p2} := by
          rw [Finset.filter_eq_self]
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> assumption
        rw [hpair, Finset.card_pair hp1_ne_p2, hxor, hb1, hb2]
        decide
      · have hb2f : B (y - 1) (d - 1) = false := by cases h : B (y - 1) (d - 1) <;> simp_all
        have hp1m : p1 ∈ on (n + 2) := hp1_iff.mpr hb1
        have hp2m : p2 ∉ on (n + 2) := by rw [hp2_iff]; simp [hb2f]
        have hsing : ({p1, p2} : Finset (ℤ × ℤ)).filter (fun q => q ∈ on (n + 2)) = {p1} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hq⟩; rfl; contradiction
          · rintro rfl; exact ⟨Or.inl rfl, hp1m⟩
        rw [hsing, Finset.card_singleton, hxor, hb1, hb2f]
        decide
      · have hb1f : B (y - 1) d = false := by cases h : B (y - 1) d <;> simp_all
        have hp1m : p1 ∉ on (n + 2) := by rw [hp1_iff]; simp [hb1f]
        have hp2m : p2 ∈ on (n + 2) := hp2_iff.mpr hb2
        have hsing : ({p1, p2} : Finset (ℤ × ℤ)).filter (fun q => q ∈ on (n + 2)) = {p2} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hq⟩; contradiction; rfl
          · rintro rfl; exact ⟨Or.inr rfl, hp2m⟩
        rw [hsing, Finset.card_singleton, hxor, hb1f, hb2]
        decide
      · have hb1f : B (y - 1) d = false := by cases h : B (y - 1) d <;> simp_all
        have hb2f : B (y - 1) (d - 1) = false := by cases h : B (y - 1) (d - 1) <;> simp_all
        have hp1m : p1 ∉ on (n + 2) := by rw [hp1_iff]; simp [hb1f]
        have hp2m : p2 ∉ on (n + 2) := by rw [hp2_iff]; simp [hb2f]
        have hemp : ({p1, p2} : Finset (ℤ × ℤ)).filter (fun q => q ∈ on (n + 2)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> assumption
        rw [hemp, Finset.card_empty, hxor, hb1f, hb2f]
        decide
    have hbi_of_card : ((nbrs ((x : ℤ), (y : ℤ))).filter
        (fun q => dist2 q ≤ dist2 ((x : ℤ), (y : ℤ)) ∧ q ∈ on (n + 2))).card = 1 →
        ((x : ℤ), (y : ℤ)) ∈ (on (n + 2)).biUnion nbrs := by
      intro hcard
      have hpos : 0 < ((nbrs ((x : ℤ), (y : ℤ))).filter
          (fun q => dist2 q ≤ dist2 ((x : ℤ), (y : ℤ)) ∧ q ∈ on (n + 2))).card := by omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter] at hq
      rw [Finset.mem_biUnion]
      exact ⟨q, hq.2.2, nbrs_symm.mp hq.1⟩
    rw [h_prev, hcard_iff]
    simp only [inFirstOctant, hx, hxy, hpar0, show (y - x) / 2 = d from rfl, true_and]
    constructor
    · rintro (⟨_, hB⟩ | ⟨_, hB⟩)
      · exact ⟨by omega, hB⟩
      · exact ⟨hy_le, hB⟩
    · rintro ⟨_, hB⟩
      by_cases hle1 : y ≤ n + 1
      · exact Or.inl ⟨hle1, hB⟩
      · exact Or.inr ⟨hbi_of_card (hcard_iff.mpr hB), hB⟩

lemma on_step_odd (n : ℕ) (ih : ∀ c, c ∈ on (n + 2) ↔ inSpec (n + 1) c)
    (x y : ℕ) (hx : 1 ≤ x) (hx_lt_y : x < y) (hpar1 : (y - x) % 2 = 1) :
    ((x : ℤ), (y : ℤ)) ∈ on (n + 3) ↔ inFirstOctant (n + 2) x y := by
  have hx_ne : (x : ℤ) ≠ 0 := by omega
  have hy_ne : (y : ℤ) ≠ 0 := by omega
  have hxy : x ≤ y := le_of_lt hx_lt_y
  have h_prev : ((x : ℤ), (y : ℤ)) ∈ on (n + 2) ↔ inFirstOctant (n + 1) x y := by
    rw [ih ((x : ℤ), (y : ℤ))]
    simp only [inSpec, Prod.ext_iff, hx_ne, hy_ne, false_and, false_or, ne_eq, not_false_eq_true,
               true_and, Int.natAbs_natCast, min_eq_left hxy, max_eq_right hxy]
  change ((x : ℤ), (y : ℤ)) ∈ step (on (n + 2)) ↔ _
  rw [mem_step_iff]
  have h_odd_xy : ((x : ℤ) + (y : ℤ)) % 2 ≠ 0 := by omega
  have hnot_prev : ((x : ℤ), (y : ℤ)) ∉ on (n + 2) := by
    rw [h_prev]; rintro ⟨_, _, _, hpar, _⟩; omega
  have hfilt_empty : (nbrs ((x : ℤ), (y : ℤ))).filter
      (fun q => dist2 q ≤ dist2 ((x : ℤ), (y : ℤ)) ∧ q ∈ on (n + 2)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro q hqn
    rintro ⟨_, hqon⟩
    have hqeven := on_even_sum (n + 2) q hqon
    rw [mem_nbrs_iff] at hqn
    rcases hqn with rfl | rfl | rfl | rfl <;> omega
  have hrhs : ¬ inFirstOctant (n + 2) x y := by rintro ⟨_, _, _, hpar, _⟩; omega
  rw [hfilt_empty, Finset.card_empty]
  simp only [hnot_prev, hrhs, false_or, iff_false, not_and]
  intro _; decide

lemma on_spec : ∀ n c, c ∈ on (n + 1) ↔ inSpec n c
  | 0, c => by
    simp only [on, Finset.mem_singleton, inSpec, inFirstOctant]
    constructor
    · rintro rfl; exact Or.inl rfl
    · rintro (rfl | ⟨_, _, h1, h2, h3, _⟩)
      · rfl
      · omega
  | 1, c => by
    rw [on_two_eq]
    refine fold_to_first_octant (fun p => p ∈ ({(0, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset (ℤ × ℤ)))
      (fun p => by simp only [rx, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega)
      (fun p => by simp only [ry, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega)
      (fun p => by simp only [sw, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega)
      (inSpec 1) (inSpec_rx 1) (inSpec_ry 1) (inSpec_sw 1)
      (fun p hp => by
        simp only [inSpec, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        rcases hp with hx | hy <;> constructor <;> intro h
        · rcases h with h | h | h | h | h
          · exact Or.inl ⟨by omega, by omega⟩
          all_goals omega
        · rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Or.inl ⟨h1, h2⟩
          · contradiction
        · rcases h with h | h | h | h | h
          · exact Or.inl ⟨by omega, by omega⟩
          all_goals omega
        · rcases h with ⟨h1, h2⟩ | ⟨_, h2, _⟩
          · exact Or.inl ⟨h1, h2⟩
          · contradiction)
      (fun x y hx hxy => by
        simp only [inSpec, inFirstOctant, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
                   Int.natAbs_natCast, min_eq_left hxy, max_eq_right hxy]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> try omega
          right
          refine ⟨by omega, by omega, hx, hxy, by omega, by omega, ?_⟩
          have hx1 : x = 1 := by omega
          have hy1 : y = 1 := by omega
          subst hx1 hy1
          exact B_zero_right (by omega)
        · rintro (⟨h1, h2⟩ | ⟨_, _, hx1, hxy1, hy1, _, _⟩)
          · omega
          · have hx_eq : x = 1 := by omega
            have hy_eq : y = 1 := by omega
            subst hx_eq hy_eq
            exact Or.inr (Or.inl ⟨rfl, rfl⟩)) c
  | n + 2, c => by
    have ih := on_spec (n + 1)
    refine fold_to_first_octant (fun p => p ∈ on (n + 3))
      (on_symm_rx (n + 3)) (on_symm_ry (n + 3)) (on_symm_sw (n + 3))
      (inSpec (n + 2)) (inSpec_rx (n + 2)) (inSpec_ry (n + 2)) (inSpec_sw (n + 2))
      (fun p hp => by
        constructor
        · intro hmem
          exact Or.inl (on_no_axis (n + 3) p hmem hp)
        · rintro (rfl | ⟨h1, h2, _⟩)
          · exact on_origin (n + 3) (by omega)
          · rcases hp with h | h <;> contradiction)
      (fun x y hx hxy => by
        have hx_ne : (x : ℤ) ≠ 0 := by omega
        have hy_ne : (y : ℤ) ≠ 0 := by omega
        simp only [inSpec, Prod.ext_iff, hx_ne, hy_ne, false_and, false_or, ne_eq, not_false_eq_true,
                   true_and, Int.natAbs_natCast, min_eq_left hxy, max_eq_right hxy]
        by_cases hxy_eq : x = y
        · subst hxy_eq; exact on_step_diag n ih x hx
        · have hx_lt_y : x < y := lt_of_le_of_ne hxy hxy_eq
          rcases Nat.mod_two_eq_zero_or_one (y - x) with hpar0 | hpar1
          · exact on_step_even n ih x y hx hx_lt_y hpar0
          · exact on_step_odd n ih x y hx hx_lt_y hpar1) c

/-! ### Part 5: Counting ON cells in the first quadrant and all 4 quadrants -/

def rowCells (t : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range t).filter (fun d => B t d = true)).biUnion fun d =>
    {(((t - 2 * d : ℕ) : ℤ), (t : ℤ)), ((t : ℤ), ((t - 2 * d : ℕ) : ℤ))}

def expectedQ1 (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico 1 (n + 1)).biUnion rowCells

lemma mem_rowCells {t : ℕ} {c : ℤ × ℤ} :
    c ∈ rowCells t ↔ 0 < c.1 ∧ 0 < c.2 ∧
      max c.1.natAbs c.2.natAbs = t ∧ (max c.1.natAbs c.2.natAbs - min c.1.natAbs c.2.natAbs) % 2 = 0 ∧
      B t ((max c.1.natAbs c.2.natAbs - min c.1.natAbs c.2.natAbs) / 2) = true := by
  simp only [rowCells, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
             Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨d, ⟨hd_lt, hB⟩, hc⟩
    have ⟨ht1, h2d⟩ := B_lt_of_true hB
    rcases hc with rfl | rfl
    · refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · simp [show t - 2 * d ≤ t by omega]
      · simp [show t - 2 * d ≤ t by omega]; omega
      · simp [show t - 2 * d ≤ t by omega, show (t - (t - 2 * d)) / 2 = d by omega, hB]
    · refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · simp [show t - 2 * d ≤ t by omega]
      · simp [show t - 2 * d ≤ t by omega]; omega
      · simp [show t - 2 * d ≤ t by omega, show (t - (t - 2 * d)) / 2 = d by omega, hB]
  · rintro ⟨hc1, hc2, hmax, hpar, hB⟩
    have ⟨ht1, _⟩ := B_lt_of_true hB
    set d := (max c.1.natAbs c.2.natAbs - min c.1.natAbs c.2.natAbs) / 2
    have hBd : B t d = true := hB
    have hd_lt : d < t := by have := (B_lt_of_true hBd).2; omega
    refine ⟨d, ⟨hd_lt, hBd⟩, ?_⟩
    rcases le_or_gt c.1.natAbs c.2.natAbs with hle | hlt
    · left
      have hc2_eq : c.2 = (t : ℤ) := by
        have : max c.1.natAbs c.2.natAbs = c.2.natAbs := max_eq_right hle
        omega
      have hc1_eq : c.1 = ((t - 2 * d : ℕ) : ℤ) := by
        have h1 : max c.1.natAbs c.2.natAbs = c.2.natAbs := max_eq_right hle
        have h2 : min c.1.natAbs c.2.natAbs = c.1.natAbs := min_eq_left hle
        omega
      exact Prod.ext hc1_eq hc2_eq
    · right
      have hc1_eq : c.1 = (t : ℤ) := by
        have : max c.1.natAbs c.2.natAbs = c.1.natAbs := max_eq_left (le_of_lt hlt)
        omega
      have hc2_eq : c.2 = ((t - 2 * d : ℕ) : ℤ) := by
        have h1 : max c.1.natAbs c.2.natAbs = c.1.natAbs := max_eq_left (le_of_lt hlt)
        have h2 : min c.1.natAbs c.2.natAbs = c.2.natAbs := min_eq_right (le_of_lt hlt)
        omega
      exact Prod.ext hc1_eq hc2_eq

lemma expectedQ1_eq_filter (n : ℕ) :
    expectedQ1 n = (on (n + 1)).filter (fun c => 0 < c.1 ∧ 0 < c.2) := by
  ext c
  simp only [expectedQ1, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter,
             on_spec, inSpec, inFirstOctant]
  constructor
  · rintro ⟨t, ⟨ht1, htn⟩, hc⟩
    rw [mem_rowCells] at hc
    rcases hc with ⟨hc1, hc2, hmax, hpar, hB⟩
    refine ⟨Or.inr ⟨by omega, by omega, ?_⟩, hc1, hc2⟩
    refine ⟨by omega, min_le_max, by omega, hpar, ?_⟩
    simp only [hmax] at hB ⊢
    exact hB
  · rintro ⟨rfl | ⟨hc1_ne, hc2_ne, hmin1, _, hmax_le, hpar, hB⟩, hc1, hc2⟩
    · simp at hc1
    · refine ⟨max c.1.natAbs c.2.natAbs, ⟨by omega, by omega⟩, ?_⟩
      exact mem_rowCells.mpr ⟨hc1, hc2, rfl, hpar, hB⟩

lemma card_rowCells {t : ℕ} (ht : 1 ≤ t) : (rowCells t).card = 2 ^ wt t - 1 := by
  let D := (Finset.range t).filter (fun d => B t d = true)
  let Dpos := D.filter (fun d => 1 ≤ d)
  have h0_mem : 0 ∈ D := by simp [D, show 0 < t by omega, B_zero_right ht]
  have hD_split : D = insert 0 Dpos := by
    ext d
    simp only [Finset.mem_insert]
    rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
    · simp [h0_mem, Dpos]
    · constructor
      · intro h; exact Or.inr (Finset.mem_filter.mpr ⟨h, hd⟩)
      · rintro (rfl | h)
        · exact h0_mem
        · exact (Finset.mem_filter.mp h).1
  have h0_not_Dpos : 0 ∉ Dpos := by simp [Dpos]
  have hD_card : D.card = Dpos.card + 1 := by
    rw [hD_split, Finset.card_insert_eq_ite, if_neg h0_not_Dpos, add_comm]
  let f : ℕ × Bool → ℤ × ℤ := fun x =>
    if x.2 then (((t - 2 * x.1 : ℕ) : ℤ), (t : ℤ)) else ((t : ℤ), ((t - 2 * x.1 : ℕ) : ℤ))
  have hrow_split : rowCells t = insert ((t : ℤ), (t : ℤ)) ((Dpos ×ˢ ({false, true} : Finset Bool)).image f) := by
    ext c
    simp only [rowCells, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image,
               Finset.mem_product]
    constructor
    · rintro ⟨d, hd, hc⟩
      change d ∈ D at hd
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
      · left; simpa using hc
      · right
        have hd_pos_mem : d ∈ Dpos := Finset.mem_filter.mpr ⟨hd, hd_pos⟩
        rcases hc with rfl | rfl
        · exact ⟨(d, true), ⟨hd_pos_mem, by simp⟩, rfl⟩
        · exact ⟨(d, false), ⟨hd_pos_mem, by simp⟩, rfl⟩
    · rintro (rfl | ⟨⟨d, s⟩, ⟨hd_pos_mem, hs⟩, rfl⟩)
      · exact ⟨0, h0_mem, by simp⟩
      · have hd_mem : d ∈ D := (Finset.mem_filter.mp hd_pos_mem).1
        refine ⟨d, hd_mem, ?_⟩
        cases s <;> simp [f]
  have hdiag_not_mem : ((t : ℤ), (t : ℤ)) ∉ (Dpos ×ˢ ({false, true} : Finset Bool)).image f := by
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range, D, Dpos]
    rintro ⟨⟨d, s⟩, ⟨⟨⟨_, hB⟩, hd_pos⟩, _⟩, hfeq⟩
    have h2d := (B_lt_of_true hB).2
    cases s <;> simp [f, Prod.ext_iff] at hfeq <;> omega
  have hf_inj : Set.InjOn f (↑(Dpos ×ˢ ({false, true} : Finset Bool))) := by
    rintro ⟨d1, s1⟩ h1 ⟨d2, s2⟩ h2 hfeq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
               Finset.mem_range, D, Dpos] at h1 h2
    have h2d1 := (B_lt_of_true h1.1.1.2).2
    have h2d2 := (B_lt_of_true h2.1.1.2).2
    have hd1 : 1 ≤ d1 := h1.1.2
    have hd2 : 1 ≤ d2 := h2.1.2
    cases s1 <;> cases s2 <;> simp [f, Prod.ext_iff] at hfeq ⊢ <;> omega
  have hrow_card : (rowCells t).card = 2 * D.card - 1 := by
    rw [hrow_split, Finset.card_insert_eq_ite, if_neg hdiag_not_mem,
        Finset.card_image_of_injOn hf_inj, Finset.card_product,
        show ({false, true} : Finset Bool).card = 2 by decide, hD_card]
    omega
  set k := Nat.log 2 t
  set r := t - 2 ^ k
  have ht0 : t ≠ 0 := by omega
  have hlog_le : 2 ^ k ≤ t := Nat.pow_log_le_self 2 ht0
  have hlt_pow : t < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) t
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hr_lt : r < 2 ^ k := by omega
  have hD_eq : D = (Finset.range (r + 1)).filter (fun d => submask d r = true) := by
    ext d
    simp only [D, Finset.mem_filter, Finset.mem_range, B, ht0, ↓reduceIte]
    constructor
    · rintro ⟨_, hsub⟩
      have hd_le := le_of_submask d r hsub
      exact ⟨by omega, hsub⟩
    · rintro ⟨hd_lt, hsub⟩
      exact ⟨by omega, hsub⟩
  have hD_pow : D.card = 2 ^ wt r := by rw [hD_eq, card_submask r]
  have hwt_t : wt t = wt r + 1 := by
    have ht_eq : t = 2 ^ k + r := by omega
    rw [ht_eq, wt_two_pow_add k r hr_lt]
  rw [hrow_card, hD_pow, hwt_t, pow_succ']

lemma card_expectedQ1 (n : ℕ) :
    (expectedQ1 n).card = ∑ t ∈ Finset.Ico 1 (n + 1), (2 ^ wt t - 1) := by
  rw [expectedQ1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t ht => ?_
    exact card_rowCells (Finset.mem_Ico.mp ht).1
  · intro t1 _ t2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc1 hc2
    rw [mem_rowCells] at hc1 hc2
    exact hne (hc1.2.2.1.symm.trans hc2.2.2.1)

end OMAA160720Helpers

open OMA.S_oeis_a160720 OMAA160720Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a160720.main := by
  intro n hn
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  let Q1 := (on (m + 1)).filter (fun c => 0 < c.1 ∧ 0 < c.2)
  let rxy (c : ℤ × ℤ) : ℤ × ℤ := (-c.1, -c.2)
  have hon_split : on (m + 1) =
      {(0, 0)} ∪ Q1 ∪ Q1.image rx ∪ Q1.image ry ∪ Q1.image rxy := by
    ext c
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Q1]
    constructor
    · intro hc
      by_cases hax : c.1 = 0 ∨ c.2 = 0
      · have h0 := on_no_axis (m + 1) c hc hax
        exact Or.inl (Or.inl (Or.inl (Or.inl h0)))
      · push Not at hax
        rcases lt_or_gt_of_ne hax.1 with hx_neg | hx_pos <;>
        rcases lt_or_gt_of_ne hax.2 with hy_neg | hy_pos
        · right
          refine ⟨rxy c, ⟨((on_symm_rx (m + 1) (ry c)).trans (on_symm_ry (m + 1) c)).mpr hc,
            by simp [rxy]; omega, by simp [rxy]; omega⟩, by simp [rxy]⟩
        · left; left; right
          refine ⟨rx c, ⟨(on_symm_rx (m + 1) c).mpr hc,
            by simp [rx]; omega, by simp [rx]; omega⟩, by simp [rx]⟩
        · left; right
          refine ⟨ry c, ⟨(on_symm_ry (m + 1) c).mpr hc,
            by simp [ry]; omega, by simp [ry]; omega⟩, by simp [ry]⟩
        · left; left; left; right
          exact ⟨hc, hx_pos, hy_pos⟩
    · rintro ((((rfl | ⟨hc, _, _⟩) | ⟨d, ⟨hd, _, _⟩, rfl⟩) | ⟨d, ⟨hd, _, _⟩, rfl⟩) | ⟨d, ⟨hd, _, _⟩, rfl⟩)
      · exact on_origin (m + 1) (by omega)
      · exact hc
      · exact (on_symm_rx (m + 1) d).mpr hd
      · exact (on_symm_ry (m + 1) d).mpr hd
      · exact ((on_symm_rx (m + 1) (ry d)).trans (on_symm_ry (m + 1) d)).mpr hd
  have hcard_on : a (m + 1) = 1 + 4 * Q1.card := by
    rw [a, hon_split]
    have hd1 : Disjoint ({(0, 0)} : Finset (ℤ × ℤ)) Q1 := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      simp only [Finset.mem_singleton] at hc1
      simp only [Finset.mem_filter, Q1] at hc2
      rw [hc1] at hc2
      omega
    have hd2 : Disjoint ({(0, 0)} ∪ Q1) (Q1.image rx) := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Q1] at hc1
      simp only [Finset.mem_image, Finset.mem_filter, Q1, rx] at hc2
      rcases hc2 with ⟨d, ⟨_, hd1, hd2⟩, rfl⟩
      rcases hc1 with hc1 | ⟨_, hc1, hc2⟩
      · simp only [Prod.ext_iff] at hc1; omega
      · omega
    have hd3 : Disjoint ({(0, 0)} ∪ Q1 ∪ Q1.image rx) (Q1.image ry) := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Q1, rx] at hc1
      simp only [Finset.mem_image, Finset.mem_filter, Q1, ry] at hc2
      rcases hc2 with ⟨d, ⟨_, hd1, hd2⟩, rfl⟩
      rcases hc1 with (hc1 | ⟨_, hc1, hc2⟩) | ⟨e, ⟨_, he1, he2⟩, hc1⟩
      · simp only [Prod.ext_iff] at hc1; omega
      · omega
      · simp only [Prod.ext_iff] at hc1; omega
    have hd4 : Disjoint ({(0, 0)} ∪ Q1 ∪ Q1.image rx ∪ Q1.image ry) (Q1.image rxy) := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Q1, rx, ry] at hc1
      simp only [Finset.mem_image, Finset.mem_filter, Q1, rxy] at hc2
      rcases hc2 with ⟨d, ⟨_, hd1, hd2⟩, rfl⟩
      rcases hc1 with ((hc1 | ⟨_, hc1, hc2⟩) | ⟨e, ⟨_, he1, he2⟩, hc1⟩) | ⟨e, ⟨_, he1, he2⟩, hc1⟩
      · simp only [Prod.ext_iff] at hc1; omega
      · omega
      · simp only [Prod.ext_iff] at hc1; omega
      · simp only [Prod.ext_iff] at hc1; omega
    rw [Finset.card_union_of_disjoint hd4,
        Finset.card_union_of_disjoint hd3,
        Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1,
        Finset.card_singleton,
        Finset.card_image_of_injective _ (fun p q hpq => by simp [rx, Prod.ext_iff] at hpq; exact Prod.ext hpq.1 hpq.2),
        Finset.card_image_of_injective _ (fun p q hpq => by simp [ry, Prod.ext_iff] at hpq; exact Prod.ext hpq.1 hpq.2),
        Finset.card_image_of_injective _ (fun p q hpq => by simp [rxy, Prod.ext_iff] at hpq; exact Prod.ext hpq.1 hpq.2)]
    ring
  have hQ1_card : Q1.card = ∑ t ∈ Finset.Ico 1 (m + 1), (2 ^ wt t - 1) := by
    dsimp only [Q1]
    rw [← expectedQ1_eq_filter m, card_expectedQ1 m]
  have hsum_rel : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), 2 ^ wt i =
      (k + 1) + ∑ t ∈ Finset.Ico 1 (k + 1), (2 ^ wt t - 1) := by
    intro k
    induction k with
    | zero => simp [wt_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      have h1 : 1 ≤ 2 ^ wt (k + 1) := Nat.one_le_two_pow
      omega
  rw [hcard_on, hQ1_card, A159912, hsum_rel m]
  omega
