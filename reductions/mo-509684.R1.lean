import OMAStatements.S_mo_509684
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local prime-free window, Lucas semiprime, and covering-system reduction of MO 509684

We reduce `OMA.S_mo_509684.main` ("there are infinitely many composite Weiming numbers `n`,
i.e., composite `n > 1` with `divisibleCount t < divisibleCount n` for all `0 < t < n`")
to two clean, complementary hypotheses `H1` and `H2`:

- **`H1` (Provable general Lucas semiprime formula):**
  For all primes `q < p`,
  `divisibleCount (q * p) = q * p + 2 - q - ((Nat.digits q p).map (· + 1)).prod`.
- **`H2` (Open arithmetic core — sparse binary primes in a congruence family):**
  There are infinitely many primes of the form `p = 2 ^ (10 + 60 * u) + 2 ^ (7 + 60 * v) + 1`.

Unconditionally proved here:
1. Basic `divisibleCount` bounds and prime evaluation:
   `divisibleCount 1 = 2`, `divisibleCount n ≤ n - 1` (`n ≥ 2`),
   `divisibleCount p = p - 1` (`p` prime), and `Nat.totient n ≤ divisibleCount n` (`n ≥ 2`).
2. **Exact Local Prime-Free Window Equivalence** (`infinite_record_iff_infinite_prime_free_window`):
   `Set.Infinite {composite Weiming numbers} ↔ Set.Infinite {m ≥ 4 | ∀ r, divisibleCount m + 1 ≤ r → r ≤ m → ¬ r.Prime}`,
   completely eliminating the global `∀ t < n` record condition.
3. **Exact Base-2 Digit Product for Weight-3 Numbers** (`digits_two_prod_pow_add_pow_add_one`):
   for all `0 < a`, `0 < b` with `a ≠ b`,
   `((Nat.digits 2 (2 ^ a + 2 ^ b + 1)).map (· + 1)).prod = 8`.
4. **4-Prime Covering System Eliminating Prime Gaps** (`pow_two_add_pow_two_add_one_mod_1155`,
   `no_prime_in_window_of_mod_1155`):
   for all `u, v : ℕ`, `p = 2 ^ (10 + 60 * u) + 2 ^ (7 + 60 * v) + 1 ≡ 1153 (mod 1155)`,
   forcing `2 ∣ 2p, 2p-2, 2p-4, 2p-6`, `5 ∣ 2p-1`, `7 ∣ 2p-3`, `3 ∣ 2p-5`, and `11 ∣ 2p-7`;
   thus all eight integers in `[2 * p - 7, 2 * p]` are automatically composite!

Credit: Thanks to `@nijv` (note `#539645`) for noting the local prime-free window reduction.
-/

namespace OMA.R_mo_509684_R1

open Finset OMA.S_mo_509684

/-! ### Part 1: Basic properties of `divisibleCount` -/

lemma divisibleCount_one : divisibleCount 1 = 2 := by
  decide

lemma divisibleCount_le {n : ℕ} (hn : 2 ≤ n) : divisibleCount n ≤ n - 1 := by
  unfold divisibleCount
  have hsub : ((Finset.range (n + 1)).filter (fun k => n ∣ n.choose k)) ⊆
      Finset.Icc 1 (n - 1) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hrange, hdvd⟩
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrange)
    have hk0 : k ≠ 0 := by
      intro h0
      subst h0
      rw [Nat.choose_zero_right] at hdvd
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have hkn : k ≠ n := by
      intro hne
      subst hne
      rw [Nat.choose_self] at hdvd
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc
    ((Finset.range (n + 1)).filter (fun k => n ∣ n.choose k)).card
        ≤ (Finset.Icc 1 (n - 1)).card := Finset.card_le_card hsub
    _ = n - 1 := by simp [Nat.card_Icc]

lemma divisibleCount_prime {p : ℕ} (hp : p.Prime) : divisibleCount p = p - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  unfold divisibleCount
  have heq : ((Finset.range (p + 1)).filter (fun k => p ∣ p.choose k)) =
      Finset.Icc 1 (p - 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hk, hdvd⟩
      have hk0 : k ≠ 0 := by
        intro h0
        subst h0
        rw [Nat.choose_zero_right] at hdvd
        exact hp.not_dvd_one hdvd
      have hkp : k ≠ p := by
        intro hne
        subst hne
        rw [Nat.choose_self] at hdvd
        exact hp.not_dvd_one hdvd
      omega
    · rintro ⟨hk1, hkp⟩
      refine ⟨by omega, hp.dvd_choose_self (by omega) (by omega)⟩
  rw [heq]
  simp [Nat.card_Icc]

lemma totient_le_divisibleCount {n : ℕ} (hn : 2 ≤ n) :
    Nat.totient n ≤ divisibleCount n := by
  rw [Nat.totient_eq_card_coprime]
  unfold divisibleCount
  apply Finset.card_le_card
  intro k hk
  rcases Finset.mem_filter.mp hk with ⟨hrange, hcop⟩
  have hklt : k < n := Finset.mem_range.mp hrange
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
  have hkpos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have : n = 1 := by simpa [Nat.Coprime] using hcop
    omega
  have hid : k * n.choose k = n * (n - 1).choose (k - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hkpos] at h1
    rw [mul_comm, ← h1, mul_comm]
  have hdvd_mul : n ∣ k * n.choose k := ⟨(n - 1).choose (k - 1), hid⟩
  exact hcop.dvd_of_dvd_mul_left hdvd_mul

/-! ### Part 2: Exact local prime-free window equivalence -/

lemma infinite_record_iff_infinite_prime_free_window :
    Set.Infinite {n : ℕ | 1 < n ∧ ¬ n.Prime ∧
        ∀ t : ℕ, 0 < t → t < n → divisibleCount t < divisibleCount n} ↔
      Set.Infinite {m : ℕ | 4 ≤ m ∧
        ∀ r : ℕ, divisibleCount m + 1 ≤ r → r ≤ m → ¬ r.Prime} := by
  constructor
  · intro hinf
    rw [Set.infinite_iff_exists_gt] at hinf ⊢
    intro M
    obtain ⟨n, ⟨hn1, hncomp, hrec⟩, hgt⟩ := hinf (max M 3)
    refine ⟨n, ⟨by omega, ?_⟩, lt_of_le_of_lt (le_max_left M 3) hgt⟩
    intro r hrlo hrhi hrp
    by_cases hrn : r = n
    · exact hncomp (hrn ▸ hrp)
    · have hlt : divisibleCount r < divisibleCount n := hrec r hrp.pos (by omega)
      rw [divisibleCount_prime hrp] at hlt
      have hr2 : 2 ≤ r := hrp.two_le
      omega
  · intro hinf
    rw [Set.infinite_iff_exists_gt] at hinf ⊢
    intro M
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max M 3 + 1)
    obtain ⟨m, ⟨hm4, hwin⟩, hm_gt⟩ := hinf q
    have hq_le_dc : q ≤ divisibleCount m := by
      by_contra hlt
      exact hwin q (by omega) (le_of_lt hm_gt) hq_prime
    have hIcc_ne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
    let Mmax := (Finset.Icc 1 m).sup' hIcc_ne divisibleCount
    have hex_att : ∃ x : ℕ, x ∈ Finset.Icc 1 m ∧ divisibleCount x = Mmax := by
      obtain ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup' hIcc_ne divisibleCount
      exact ⟨x, hx, hxmax.symm⟩
    classical
    let n := Nat.find hex_att
    have hn_spec : n ∈ Finset.Icc 1 m ∧ divisibleCount n = Mmax := Nat.find_spec hex_att
    have hn_mem : n ∈ Finset.Icc 1 m := hn_spec.1
    have hn_dc : divisibleCount n = Mmax := hn_spec.2
    have hle_Mmax : divisibleCount m ≤ Mmax :=
      Finset.le_sup' divisibleCount (Finset.mem_Icc.mpr ⟨by omega, le_refl m⟩)
    have hq_le_dcn : q ≤ divisibleCount n := le_trans hq_le_dc (hn_dc ▸ hle_Mmax)
    have hn_gt_q : q < n := by
      by_contra hle
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem).1
      by_cases h1 : n = 1
      · rw [h1, divisibleCount_one] at hq_le_dcn
        omega
      · have hdc_le := divisibleCount_le (by omega : 2 ≤ n)
        omega
    have hn_comp : ¬ n.Prime := by
      have hn_le_m : n ≤ m := (Finset.mem_Icc.mp hn_mem).2
      have hdc_le := divisibleCount_le (by omega : 2 ≤ n)
      exact hwin n (by omega) hn_le_m
    have hn_rec : ∀ t : ℕ, 0 < t → t < n → divisibleCount t < divisibleCount n := by
      intro t ht0 htn
      have ht_mem : t ∈ Finset.Icc 1 m :=
        Finset.mem_Icc.mpr ⟨ht0, le_trans (le_of_lt htn) (Finset.mem_Icc.mp hn_mem).2⟩
      have ht_le : divisibleCount t ≤ Mmax := Finset.le_sup' divisibleCount ht_mem
      have ht_ne : divisibleCount t ≠ Mmax := fun heq =>
        Nat.find_min hex_att htn ⟨ht_mem, heq⟩
      rw [hn_dc]
      omega
    exact ⟨n, ⟨by omega, hn_comp, hn_rec⟩, by omega⟩

/-! ### Part 3: Exact base-2 digit product of Hamming-weight-3 integers -/

lemma digits_two_map_prod_add_one (n : ℕ) :
    ((Nat.digits 2 n).map (· + 1)).prod = 2 ^ (Nat.digits 2 n).sum := by
  have hgen : ∀ l : List ℕ, (∀ d ∈ l, d < 2) → (l.map (· + 1)).prod = 2 ^ l.sum := by
    intro l
    induction l with
    | nil =>
      intro _
      simp
    | cons d ds ih =>
      intro hlt
      have hd : d = 0 ∨ d = 1 := by
        have := hlt d (by simp)
        omega
      have hds := ih (fun x hx => hlt x (by simp [hx]))
      simp only [List.map_cons, List.prod_cons, List.sum_cons, hds, pow_add]
      rcases hd with rfl | rfl <;> ring
  exact hgen (Nat.digits 2 n) (fun d hd => Nat.digits_lt_base (by decide) hd)

lemma digits_two_sum_two_mul_add_one (k : ℕ) :
    (Nat.digits 2 (2 * k + 1)).sum = 1 + (Nat.digits 2 k).sum := by
  have h : 2 * k + 1 = 1 + 2 * k := by ring
  rw [h, Nat.digits_add 2 (by decide) 1 k (by decide) (Or.inl (by decide))]
  simp

lemma digits_two_sum_two_mul {k : ℕ} (hk : 0 < k) :
    (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
  have h : 2 * k = 0 + 2 * k := by ring
  rw [h, Nat.digits_add 2 (by decide) 0 k (by decide) (Or.inr (by omega))]
  simp

lemma digits_two_sum_pow_two_mul (r : ℕ) {k : ℕ} (hk : 0 < k) :
    (Nat.digits 2 (2 ^ r * k)).sum = (Nat.digits 2 k).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 2 ^ (r + 1) * k = 2 * (2 ^ r * k) := by ring
    rw [h1, digits_two_sum_two_mul (Nat.mul_pos (Nat.pow_pos (by decide)) hk), ih]

lemma digits_two_sum_pow_add_pow_add_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (Nat.digits 2 (2 ^ a + 2 ^ b + 1)).sum = 3 := by
  suffices h : ∀ x y : ℕ, 0 < y → y < x → (Nat.digits 2 (2 ^ x + 2 ^ y + 1)).sum = 3 by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [add_comm (2 ^ a) (2 ^ b)]
      exact h b a ha hlt
    · exact h a b hb hgt
  intro x y hy hlt
  have h1 : 2 ^ x + 2 ^ y + 1 = 2 * (2 ^ (y - 1) * (2 ^ (x - y) + 1)) + 1 := by
    rw [mul_add, mul_one, mul_add, ← pow_add, ← pow_succ', ← pow_succ']
    have hxy1 : (y - 1) + (x - y) + 1 = x := by omega
    have hy1 : (y - 1) + 1 = y := by omega
    rw [hxy1, hy1]
  have h2 : 2 ^ (x - y) + 1 = 2 * (2 ^ (x - y - 1) * 1) + 1 := by
    rw [mul_one, ← pow_succ']
    have hxy : (x - y - 1) + 1 = x - y := by omega
    rw [hxy]
  rw [h1, digits_two_sum_two_mul_add_one,
    digits_two_sum_pow_two_mul (y - 1) (by positivity),
    h2, digits_two_sum_two_mul_add_one,
    digits_two_sum_pow_two_mul (x - y - 1) (by decide)]
  have hdig1 : (Nat.digits 2 1).sum = 1 := by decide
  rw [hdig1]

lemma digits_two_prod_pow_add_pow_add_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ((Nat.digits 2 (2 ^ a + 2 ^ b + 1)).map (· + 1)).prod = 8 := by
  rw [digits_two_map_prod_add_one, digits_two_sum_pow_add_pow_add_one ha hb hab]
  norm_num

/-! ### Part 4: 4-prime covering system mod `1155 = 3 * 5 * 7 * 11` -/

lemma pow_two_add_pow_two_add_one_mod_1155 (u v : ℕ) :
    (2 ^ (10 + 60 * u) + 2 ^ (7 + 60 * v) + 1) % 1155 = 1153 := by
  have h60 : 2 ^ 60 ≡ 1 [MOD 1155] := by decide
  have hu : 2 ^ (10 + 60 * u) ≡ 2 ^ 10 [MOD 1155] := by
    rw [pow_add, pow_mul]
    have h1 := (h60.pow u).mul_left (2 ^ 10)
    simpa [one_pow, mul_one] using h1
  have hv : 2 ^ (7 + 60 * v) ≡ 2 ^ 7 [MOD 1155] := by
    rw [pow_add, pow_mul]
    have h1 := (h60.pow v).mul_left (2 ^ 7)
    simpa [one_pow, mul_one] using h1
  have hsum : 2 ^ (10 + 60 * u) + 2 ^ (7 + 60 * v) + 1 ≡ 2 ^ 10 + 2 ^ 7 + 1 [MOD 1155] :=
    (hu.add hv).add_right 1
  have hbase : 2 ^ 10 + 2 ^ 7 + 1 ≡ 1153 [MOD 1155] := by decide
  exact hsum.trans hbase

lemma not_prime_of_dvd_of_lt {d r : ℕ} (hd : 2 ≤ d) (hdlt : d < r) (hdvd : d ∣ r) :
    ¬ r.Prime := by
  intro hr
  rcases hr.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

lemma no_prime_in_window_of_mod_1155 {p : ℕ} (hp12 : 12 ≤ p) (hmod : p % 1155 = 1153) :
    ∀ r : ℕ, 2 * p - 7 ≤ r → r ≤ 2 * p → ¬ r.Prime := by
  intro r hrlo hrhi
  have hcases : r = 2 * p ∨ r = 2 * p - 1 ∨ r = 2 * p - 2 ∨ r = 2 * p - 3 ∨
      r = 2 * p - 4 ∨ r = 2 * p - 5 ∨ r = 2 * p - 6 ∨ r = 2 * p - 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by omega) (by omega)
  · exact not_prime_of_dvd_of_lt (d := 5) (by decide) (by omega) (by omega)
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by omega) (by omega)
  · exact not_prime_of_dvd_of_lt (d := 7) (by decide) (by omega) (by omega)
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by omega) (by omega)
  · exact not_prime_of_dvd_of_lt (d := 3) (by decide) (by omega) (by omega)
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by omega) (by omega)
  · exact not_prime_of_dvd_of_lt (d := 11) (by decide) (by omega) (by omega)

/-! ### Part 5: Residual hypotheses `H1`, `H2` and main reduction theorem -/

/-- Residual Hypothesis 1 (provable general Lucas semiprime formula):
for all primes `q < p`, `divisibleCount (q * p) = q * p + 2 - q - ((Nat.digits q p).map (· + 1)).prod`. -/
def H1 : Prop :=
  ∀ q p : ℕ, q.Prime → p.Prime → q < p →
    divisibleCount (q * p) = q * p + 2 - q - ((Nat.digits q p).map (· + 1)).prod

/-- Residual Hypothesis 2 (open core — sparse binary primes in the covering family):
there are infinitely many primes of the form `p = 2 ^ (10 + 60 * u) + 2 ^ (7 + 60 * v) + 1`. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ∃ u v : ℕ, p = 2 ^ (10 + 60 * u) + 2 ^ (7 + 60 * v) + 1}

/-- Reduction of `OMA.S_mo_509684.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_509684.main := by
  intro hH1 hH2
  rw [infinite_record_iff_infinite_prime_free_window, Set.infinite_iff_exists_gt]
  unfold H2 at hH2
  rw [Set.infinite_iff_exists_gt] at hH2
  intro M
  obtain ⟨p, ⟨hp_prime, u, v, rfl⟩, hp_gt⟩ := hH2 (max M 12)
  have hp12 : 12 ≤ 2 ^ (10 + 60 * u) + 2 ^ (7 + 60 * v) + 1 := by omega
  have h2lt : 2 < 2 ^ (10 + 60 * u) + 2 ^ (7 + 60 * v) + 1 := by omega
  have hne : 10 + 60 * u ≠ 7 + 60 * v := by omega
  have hdc : divisibleCount (2 * (2 ^ (10 + 60 * u) + 2 ^ (7 + 60 * v) + 1)) =
      2 * (2 ^ (10 + 60 * u) + 2 ^ (7 + 60 * v) + 1) - 8 := by
    have h1 := hH1 2 (2 ^ (10 + 60 * u) + 2 ^ (7 + 60 * v) + 1) Nat.prime_two hp_prime h2lt
    rw [digits_two_prod_pow_add_pow_add_one (by omega) (by omega) hne] at h1
    omega
  have hmod := pow_two_add_pow_two_add_one_mod_1155 u v
  refine ⟨2 * (2 ^ (10 + 60 * u) + 2 ^ (7 + 60 * v) + 1), ⟨by omega, ?_⟩, by omega⟩
  intro r hrlo hrhi
  rw [hdc] at hrlo
  exact no_prime_in_window_of_mod_1155 hp12 hmod r (by omega) hrhi

end OMA.R_mo_509684_R1
