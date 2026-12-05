import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1
import Mathlib

/-!
# Finite endpoint and missing-residue tests for the sparse prime frontier

Work in the stationary frame with positive integer relative speeds. For q = k + 1,
the first two steps below retain all hypotheses of the parent problem.
The time search in each step is finite for each fixed tuple: runner i enters a
safe interval at (q*a+1)/(q*wᵢ), with 0 ≤ a < wᵢ. A feasible time can be moved
back to the latest left endpoint of the safe intervals that contain it.

Before searching these endpoints, use the 23-grid for q < 19 and the 43-grid
for q ≥ 19. At either prime p, in the absence of zero residues a counterexample
must occupy ±b or ±2b for each nonzero sign class b. The second alternative can
block a time only if 2*q < p; otherwise every sign class must be represented.
For p=43 the pairs form three 7-cycles, each of which needs four occupied
vertices. The statement concerns the specific open child of the preceding reduction.

For nineteen runners, the last two hypotheses treat structured speed lists.
From inside a block of fourteen consecutive speeds, the positive relative
speeds fit into 1 through 13 and five larger differences. From outside, they
fit into a translated block of fourteen positive speeds and four differences.
The second endpoint hypothesis only has to treat tuples outside these families.

Credit: @strickvl. The parent conditions and target come from PR 20424.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1

def H1 : Prop :=
  ∀ (k : ℕ), 10 ≤ k → Nat.Prime (k + 1) → ∀ (w : Fin k → ℕ),
    (∀ i, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => (k + 1) ∣ w i)).card ≤ k / 2 - 1 →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ k + 1 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → k + 1 < p → p ≤ 2 * k + 1 → (∃ i, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤
      (Nat.choose (k + 1) 2) ^ (k - 1) →
    k + 1 < 19 →
    ((∃ i, w i % 23 = 0) ∨ ∀ b : Fin 23, 0 < b.val → b.val ≤ 11 →
      ∃ i, let s := min (w i % 23) (23 - w i % 23)
           s = b.val ∨ (2 * (k + 1) < 23 ∧ s = min (2*b.val % 23) (23 - 2*b.val % 23))) →
    ∃ (i : Fin k) (a : Fin (w i)), ∀ j,
      let q := k + 1
      let d := q * w i
      let r := ((q * a.val + 1) * w j) % d
      d ≤ q*r ∧ q*r ≤ (q-1)*d

def H2 : Prop :=
  ∀ (k : ℕ), 10 ≤ k → Nat.Prime (k + 1) → ∀ (w : Fin k → ℕ),
    (∀ i, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => (k + 1) ∣ w i)).card ≤ k / 2 - 1 →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ k + 1 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → k + 1 < p → p ≤ 2 * k + 1 → (∃ i, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤
      (Nat.choose (k + 1) 2) ^ (k - 1) →
    19 ≤ k + 1 →
    ((∃ i, w i % 43 = 0) ∨ ∀ b : Fin 43, 0 < b.val → b.val ≤ 21 →
      ∃ i, let s := min (w i % 43) (43 - w i % 43)
           s = b.val ∨ (2 * (k + 1) < 43 ∧ s = min (2*b.val % 43) (43 - 2*b.val % 43))) →
    ¬ (k = 18 ∧ ∃ a b c d e : ℕ, 14 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧
      ∀ i, w i ∈ List.range' 1 13 ++ [a,b,c,d,e]) →
    ¬ (k = 18 ∧ ∃ m a b c d : ℕ, 0 < m ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      ∀ i, w i ∈ List.range' m 14 ++ [a,b,c,d]) →
    ∃ (i : Fin k) (a : Fin (w i)), ∀ j,
      let q := k + 1
      let d := q * w i
      let r := ((q * a.val + 1) * w j) % d
      d ≤ q*r ∧ q*r ≤ (q-1)*d

def H3 : Prop :=
  ∀ a b c d e : ℕ, 14 ≤ a → a < b → b < c → c < d → d < e →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' 1 13 ++ [a,b,c,d,e],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

def H4 : Prop :=
  ∀ m a b c d : ℕ, 0 < m → 0 < a → 0 < b → 0 < c → 0 < d →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a,b,c,d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

section ReductionProofs

private lemma dist_iff_fract (x δ : ℝ) :
    δ ≤ dist (x : UnitAddCircle) 0 ↔ δ ≤ Int.fract x ∧ δ ≤ 1 - Int.fract x := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, abs_sub_round_eq_min, le_min_iff]

/-- If a tuple ever attains separation `1/q`, it does so at an entry time of
one runner, among the finitely many entry times in a single lap of the clock. -/
theorem exists_endpoint {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (q : ℕ) (hq : 0 < q)
    (h : ∃ t : ℝ, ∀ i, 1 / (q : ℝ) ≤ dist ((t * w i : ℝ) : UnitAddCircle) 0) :
    ∃ (i : ι) (a : ℕ), a < w i ∧
      let t := ((q * a + 1 : ℕ) : ℝ) / ((q * w i : ℕ) : ℝ)
      0 ≤ t ∧ t < 1 ∧ ∀ j, 1 / (q : ℝ) ≤ dist ((t * w j : ℝ) : UnitAddCircle) 0 := by
  classical
  obtain ⟨t, ht⟩ := h
  let s := Int.fract t
  let δ : ℝ := 1 / q
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hs₀ : 0 ≤ s := Int.fract_nonneg t
  have hs₁ : s < 1 := Int.fract_lt_one t
  have hw' (j : ι) : 0 < (w j : ℝ) := by exact_mod_cast hw j
  have hperiod (j : ι) : Int.fract (s * w j) = Int.fract (t * w j) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨-⌊t⌋ * w j, ?_⟩
    change (t - (⌊t⌋ : ℝ)) * (w j : ℝ) - t * w j = ((-⌊t⌋ * (w j : ℤ) : ℤ) : ℝ)
    push_cast
    ring
  let k (j : ι) : ℤ := ⌊s * w j⌋
  have hinterval (j : ι) : k j + δ ≤ s * w j ∧ s * w j ≤ k j + 1 - δ := by
    have hj := (dist_iff_fract (t * w j) δ).mp (ht j)
    rw [← hperiod j] at hj
    change δ ≤ s * w j - (k j : ℝ) ∧ δ ≤ 1 - (s * w j - (k j : ℝ)) at hj
    obtain ⟨hlo, hhi⟩ := hj
    constructor <;> linarith
  let left (j : ι) := ((k j : ℝ) + δ) / w j
  have hleft (j : ι) : left j ≤ s := (div_le_iff₀ (hw' j)).mpr (hinterval j).1
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image left Finset.univ_nonempty
  have hki : 0 ≤ k i := Int.floor_nonneg.mpr (mul_nonneg hs₀ (hw' i).le)
  have hki' : k i < (w i : ℤ) := by
    exact Int.floor_lt.mpr (by simpa using mul_lt_mul_of_pos_right hs₁ (hw' i))
  let a := (k i).toNat
  have ha : (a : ℤ) = k i := Int.toNat_of_nonneg hki
  refine ⟨i, a, by exact_mod_cast (ha.trans_lt hki'), ?_⟩
  have ha' : (a : ℝ) = k i := by exact_mod_cast ha
  have he : ((q * a + 1 : ℕ) : ℝ) / ((q * w i : ℕ) : ℝ) = left i := by
    dsimp [left, δ]
    push_cast
    rw [ha']
    field_simp
  dsimp only
  rw [he]
  refine ⟨div_nonneg (add_nonneg (by exact_mod_cast hki) hδ.le) (hw' i).le,
    (hleft i).trans_lt hs₁, ?_⟩
  intro j
  have hlo : (k j : ℝ) + δ ≤ left i * w j :=
    (div_le_iff₀ (hw' j)).mp (hi j (Finset.mem_univ j))
  have hhi : left i * w j ≤ (k j : ℝ) + 1 - δ :=
    (mul_le_mul_of_nonneg_right (hleft i) (hw' j).le).trans (hinterval j).2
  have hfloor : ⌊left i * w j⌋ = k j := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  apply (dist_iff_fract _ δ).mpr
  rw [Int.fract, hfloor]
  constructor <;> linarith

theorem rational_time_iff (a b w q : ℕ) (hb : 0 < b) (hq : 2 ≤ q) :
    1 / (q : ℝ) ≤ dist ((((a : ℝ) / b * w : ℝ) : UnitAddCircle)) 0 ↔
      b ≤ q * ((a * w) % b) ∧ q * ((a * w) % b) ≤ (q - 1) * b := by
  have hpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hmul : (a : ℝ) / b * w = ((a * w : ℕ) : ℝ) / b := by push_cast; ring
  rw [hmul, dist_zero_right, UnitAddCircle.norm_eq, abs_sub_round_div_natCast_eq,
    div_le_div_iff₀ hpos hb', one_mul, Nat.cast_min, min_mul_of_nonneg _ _ hpos.le,
    le_min_iff]
  have hr := Nat.mod_lt (a * w) hb
  have hq' : 1 ≤ q := by omega
  rw [Nat.cast_sub hr.le]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · exact_mod_cast (by linarith : (b : ℝ) ≤ q * (((a * w) % b : ℕ) : ℝ))
    · have h : (q : ℝ) * (((a * w) % b : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * b := by
        rw [Nat.cast_sub hq']
        push_cast
        linarith
      exact_mod_cast h
  · rintro ⟨h₁, h₂⟩
    have h₁' : (b : ℝ) ≤ q * (((a * w) % b : ℕ) : ℝ) := by exact_mod_cast h₁
    have h₂' : (q : ℝ) * (((a * w) % b : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * b := by exact_mod_cast h₂
    rw [Nat.cast_sub hq'] at h₂'
    push_cast at h₂'
    constructor <;> linarith

/-- Exact endpoint test, in both directions, for any fixed nonempty tuple. -/
theorem endpoint_test_iff {k q : ℕ} (hk : 0 < k) (hq : 2 ≤ q) (w : Fin k → ℕ)
    (hw : ∀ i, 0 < w i) :
    (∃ t : ℝ, 0 ≤ t ∧ ∀ j, 1 / (q : ℝ) ≤ dist ((t * w j : ℝ) : UnitAddCircle) 0) ↔
    ∃ (i : Fin k) (a : Fin (w i)), ∀ j,
      let d := q * w i
      let r := ((q * a.val + 1) * w j) % d
      d ≤ q*r ∧ q*r ≤ (q-1)*d := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  constructor
  · rintro ⟨t, _, ht⟩
    obtain ⟨i, a, ha, _, _, hall⟩ := exists_endpoint w hw q (by omega) ⟨t, ht⟩
    exact ⟨i, ⟨a, ha⟩, fun j => (rational_time_iff _ _ _ q (Nat.mul_pos (by omega) (hw i)) hq).mp (hall j)⟩
  · rintro ⟨i, a, hall⟩
    exact ⟨((q * a.val + 1 : ℕ) : ℝ) / ((q * w i : ℕ) : ℝ), by positivity,
      fun j => (rational_time_iff _ _ _ q (Nat.mul_pos (by omega) (hw i)) hq).mpr (hall j)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem inverse_table_23 : ∀ b : Fin 23, 0 < b.val → b.val ≤ 23/2 →
    ∃ a : Fin 23, ∀ r : Fin 23, 0 < r.val →
      let u := min ((a.val*r.val) % 23) (23 - (a.val*r.val) % 23)
      let s := min r.val (23 - r.val)
      0 < u ∧ (u = 1 → s = b.val) ∧ (u = 2 → s = min (2*b.val % 23) (23 - 2*b.val % 23)) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem inverse_table_43 : ∀ b : Fin 43, 0 < b.val → b.val ≤ 43/2 →
    ∃ a : Fin 43, ∀ r : Fin 43, 0 < r.val →
      let u := min ((a.val*r.val) % 43) (43 - (a.val*r.val) % 43)
      let s := min r.val (43 - r.val)
      0 < u ∧ (u = 1 → s = b.val) ∧ (u = 2 → s = min (2*b.val % 43) (43 - 2*b.val % 43)) := by decide +kernel

private lemma grid_or_cover {k q p : ℕ} (w : Fin k → ℕ) (hq : 2 ≤ q)
    (hp : 0 < p) (hsize : p ≤ 3*q) (table : ∀ b : Fin p, 0 < b.val → b.val ≤ p/2 →
    ∃ a : Fin p, ∀ r : Fin p, 0 < r.val →
      let u := min ((a.val*r.val) % p) (p - (a.val*r.val) % p)
      let s := min r.val (p - r.val)
      0 < u ∧ (u = 1 → s = b.val) ∧ (u = 2 → s = min (2*b.val % p) (p - 2*b.val % p))) :
    (∃ t : ℝ, 0 ≤ t ∧ ∀ j, 1 / (q : ℝ) ≤ dist ((t * w j : ℝ) : UnitAddCircle) 0) ∨
    ((∃ i, w i % p = 0) ∨ ∀ b : Fin p, 0 < b.val → b.val ≤ p/2 →
      ∃ i, let s := min (w i % p) (p - w i % p)
           s = b.val ∨ (2*q < p ∧ s = min (2*b.val % p) (p - 2*b.val % p))) := by
  classical
  by_cases hz : ∃ i, w i % p = 0
  · exact Or.inr (Or.inl hz)
  apply or_iff_not_imp_right.mpr
  intro h
  replace h := not_or.mp h
  obtain ⟨_, hn⟩ := h
  push Not at hn
  obtain ⟨b, hb, hb', hmiss⟩ := hn
  obtain ⟨a, ha⟩ := table b hb hb'
  refine ⟨(a.val : ℝ) / p, by positivity, fun j => (rational_time_iff _ _ _ q hp hq).mpr ?_⟩
  let r : Fin p := ⟨w j % p, Nat.mod_lt _ hp⟩
  have hr : 0 < r.val := Nat.pos_of_ne_zero (fun e => hz ⟨j,e⟩)
  have hmod : (a.val*r.val) % p = (a.val*w j) % p := Nat.mul_mod_mod _ _ _
  have htab := ha r hr
  dsimp only at htab
  rw [hmod] at htab
  have hm := hmiss j
  let x := (a.val*w j) % p
  let u := min x (p-x)
  have hu : p ≤ u*q := by
    by_cases hh : 3 ≤ u
    · exact hsize.trans (Nat.mul_le_mul_right _ hh)
    by_cases he : u = 1
    · exact False.elim (hm (Or.inl (htab.2.1 he)))
    have h₂ : u = 2 := by
      have : 0 < u := htab.1
      omega
    have hfit : ¬ 2*q < p := fun hf => hm (Or.inr ⟨hf, htab.2.2 h₂⟩)
    rw [h₂]
    omega
  have lo := hu.trans (Nat.mul_le_mul_right q (min_le_left x (p-x)))
  have hi := hu.trans (Nat.mul_le_mul_right q (min_le_right x (p-x)))
  have hx : x ≤ p := (Nat.mod_lt _ hp).le
  have hsum : (p-x)*q + x*q = p*q := by rw [← Nat.add_mul, Nat.sub_add_cancel hx]
  have hqsum : (q-1)*p + p = p*q := by
    rw [← Nat.succ_mul, (show (q-1).succ = q by omega), Nat.mul_comm]
  change p ≤ q*x ∧ q*x ≤ (q-1)*p
  rw [Nat.mul_comm q x]
  omega

end ReductionProofs

theorem main : H1 → H2 → H3 → H4 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1.H1 := by
  intro h₁ h₂ h₃ h₄ k hk hkprime w hpos hmono hgcd herase hdvd hsparse hfirst hsecond hgap hbound
  have he := (endpoint_test_iff (by omega : 0 < k) (by omega : 2 ≤ k+1) w hpos).mpr
  by_cases hsmall : k+1 < 19
  · obtain h | h := grid_or_cover (p := 23) w (by omega : 2 ≤ k+1) (by decide) (by omega) inverse_table_23
    · exact h
    · exact he (h₁ k hk hkprime w hpos hmono hgcd herase hdvd hsparse hfirst hsecond hgap hbound hsmall h)
  · obtain h | h := grid_or_cover (p := 43) w (by omega : 2 ≤ k+1) (by decide) (by omega) inverse_table_43
    · exact h
    · by_cases hc : k = 18 ∧ ∃ a b c d e : ℕ, 14 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧
      ∀ i, w i ∈ List.range' 1 13 ++ [a,b,c,d,e]
      · obtain ⟨rfl,a,b,c,d,e,ha,hab,hbc,hcd,hde,hin⟩ := hc
        obtain ⟨t,ht,hs⟩ := h₃ a b c d e ha hab hbc hcd hde
        exact ⟨t,ht,fun i => by simpa using hs _ (hin i)⟩
      by_cases hb : k = 18 ∧ ∃ m a b c d : ℕ, 0 < m ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      ∀ i, w i ∈ List.range' m 14 ++ [a,b,c,d]
      · obtain ⟨rfl,m,a,b,c,d,hm,ha,hb,hc,hd,hin⟩ := hb
        obtain ⟨t,ht,hs⟩ := h₄ m a b c d hm ha hb hc hd
        exact ⟨t,ht,fun i => by simpa using hs _ (hin i)⟩
      exact he (h₂ k hk hkprime w hpos hmono hgcd herase hdvd hsparse hfirst hsecond hgap hbound (by omega) h hc hb)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1
