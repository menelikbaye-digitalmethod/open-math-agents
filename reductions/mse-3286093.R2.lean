import OMAStatements.S_mse_3286093
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
An independent split by the gcd of the larger exponents. The forced exponent and the
ordering of the two leading powers are from @ovolee37's R1. For a common divisor,
the distance between the integral roots bounds the difference of the powers. In
particular the common-divisor branch has n < 5m, n < 4m for m ≥ 4, and n < 3m for
m ≥ 9. Both branches also impose a logarithmic base-separation bound and the condition
that every prime's minimum valuation across the four summands occurs at least twice.
-/

-- Uses note #69816

namespace OMA.R_mse_3286093_R2

open OMA.S_mse_3286093

def H1 : Prop :=
  ∀ a m n : ℕ, 2 ≤ a → a < m → m ≤ n →
    let b := Nat.log a (m ^ n) + 1
    n < b → b.Coprime n →
    (a : ℝ) * (((b : ℝ) - n) * Real.log a - Real.log 2) < n * ((m : ℝ) - a) →
    (a ^ b).gcd ((m ^ n).gcd (n ^ m)) = (b ^ a).gcd ((m ^ n).gcd (n ^ m)) →
    (m ^ n).gcd ((a ^ b).gcd (b ^ a)) = (n ^ m).gcd ((a ^ b).gcd (b ^ a)) →
    L a b ≠ L m n

def H2 : Prop :=
  ∀ a m n : ℕ, 2 ≤ a → a < m → m ≤ n →
    let b := Nat.log a (m ^ n) + 1
    let divisor := b.gcd n
    let outer := a ^ (b / divisor)
    let inner := m ^ (n / divisor)
    n < b → 2 ≤ divisor → inner < outer →
    (outer - inner) * outer ^ (divisor - 1) + b ^ a ≤ n ^ m →
    (m ^ n) ^ (divisor - 1) < (n ^ m) ^ divisor →
    n < 5 * m → (4 ≤ m → n < 4 * m) → (9 ≤ m → n < 3 * m) →
    (a : ℝ) * (((b : ℝ) - n) * Real.log a - Real.log 2) < n * ((m : ℝ) - a) →
    (a ^ b).gcd ((m ^ n).gcd (n ^ m)) = (b ^ a).gcd ((m ^ n).gcd (n ^ m)) →
    (m ^ n).gcd ((a ^ b).gcd (b ^ a)) = (n ^ m).gcd ((a ^ b).gcd (b ^ a)) →
    L a b ≠ L m n

section Assembly

private theorem tangent (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    x * (Real.log y - Real.log x) < y - x := by
  have hy := hx.trans hxy
  have h := Real.log_lt_sub_one_of_pos (div_pos hy hx)
    (ne_of_gt ((one_lt_div hx).2 hxy))
  rw [Real.log_div hy.ne' hx.ne'] at h
  have h' := mul_lt_mul_of_pos_left h hx
  calc
    x * (Real.log y - Real.log x) < x * (y / x - 1) := h'
    _ = y - x := by field_simp

private theorem log_bound (a b m n : ℕ) (ha : 2 ≤ a) (hn : 2 ≤ n)
    (ham : a < m) (hnb : n < b) (hp : a ^ b ≤ m ^ n) (hq : n ^ m ≤ b ^ a) :
    Real.log a * Real.log n < 1 := by
  have ha' : 0 < (a : ℝ) := by positivity
  have hn' : 0 < (n : ℝ) := by positivity
  have ham' : (a : ℝ) < m := by exact_mod_cast ham
  have hnb' : (n : ℝ) < b := by exact_mod_cast hnb
  have hp' : (a : ℝ) ^ b ≤ (m : ℝ) ^ n := by exact_mod_cast hp
  have hq' : (n : ℝ) ^ m ≤ (b : ℝ) ^ a := by exact_mod_cast hq
  have hpl := Real.log_le_log (pow_pos ha' _) hp'
  have hql := Real.log_le_log (pow_pos hn' _) hq'
  rw [Real.log_pow, Real.log_pow] at hpl hql
  have h₁ : a * ((b : ℝ) - n) * Real.log a < n * ((m : ℝ) - a) := by
    have hl := mul_lt_mul_of_pos_left (tangent a m ha' ham') hn'
    have hr := mul_le_mul_of_nonneg_left hpl ha'.le
    linarith
  have h₂ : n * ((m : ℝ) - a) * Real.log n < a * ((b : ℝ) - n) := by
    have hl := mul_lt_mul_of_pos_left (tangent n b hn' hnb') ha'
    have hr := mul_le_mul_of_nonneg_left hql hn'.le
    linarith
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hprod := mul_lt_mul_of_pos_right h₁ hlogn
  have hfactor : 0 < (a : ℝ) * ((b : ℝ) - n) := mul_pos ha' (sub_pos.mpr hnb')
  apply (mul_lt_mul_iff_right₀ hfactor).mp
  linarith [hprod.trans h₂]

private theorem small_table :
    ∀ (a m n : Fin 8) (b : Fin 21),
      2 ≤ a.val → a.val < m.val → m.val ≤ n.val → n.val < b.val →
      a.val ^ b.val ≤ m.val ^ n.val → n.val ^ m.val ≤ b.val ^ a.val → False := by
  decide +kernel

/-- On strictly nested pairs, the outer pair cannot have both its first
power at most the inner first power and its second power at least the inner
second power. -/
private theorem not_reverse_dominance (a b m n : ℕ) (ha : 2 ≤ a)
    (ham : a < m) (hmn : m ≤ n) (hnb : n < b)
    (hp : a ^ b ≤ m ^ n) (hq : n ^ m ≤ b ^ a) : False := by
  by_cases hn : 8 ≤ n
  · have bound := log_bound a b m n ha (by omega) ham hnb hp hq
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 3 using 1 <;> norm_num
    have hla := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ a by exact_mod_cast ha)
    have hln := Real.log_le_log (by norm_num : (0 : ℝ) < 8)
        (show (8 : ℝ) ≤ n by exact_mod_cast hn)
    rw [h8] at hln
    have hl2 := Real.log_two_gt_d9
    have ha₁ : (2 : ℝ) / 3 < Real.log (a : ℝ) := by linarith
    have hn₁ : (2 : ℝ) < Real.log (n : ℝ) := by linarith
    nlinarith [mul_lt_mul_of_pos_right ha₁ (show 0 < Real.log (n : ℝ) by linarith)]
  · have hb : b < 21 := by
      by_contra! hb
      have h1 := Nat.pow_le_pow_right (show 0 < 2 by decide) hb
      have h2 := Nat.pow_le_pow_left ha b
      have h3 := Nat.pow_le_pow_left (show m ≤ 7 by omega) n
      have h4 := Nat.pow_le_pow_right (show 0 < 7 by decide) (show n ≤ 7 by omega)
      omega
    exact small_table ⟨a, by omega⟩ ⟨m, by omega⟩ ⟨n, by omega⟩ ⟨b, hb⟩ ha ham hmn hnb hp hq

private theorem collision_term_order (a b m n : ℕ) (ha : 2 ≤ a)
    (ham : a < m) (hmn : m ≤ n) (hnb : n < b)
    (heq : a ^ b + b ^ a = m ^ n + n ^ m) :
    m ^ n < a ^ b ∧ b ^ a < n ^ m := by
  have hmain : m ^ n < a ^ b := by
    by_contra! hp
    exact not_reverse_dominance a b m n ha ham hmn hnb hp (by omega)
  omega

private theorem inner_power_order (m n : ℕ) (hm : 3 ≤ m) (hmn : m ≤ n) :
    n ^ m ≤ m ^ n := by
  have hm' : 3 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have he : Real.exp 1 ≤ (m : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h := Real.log_div_self_antitoneOn (a := (m : ℝ)) (b := (n : ℝ)) he (he.trans hmn') hmn'
  have hlog := (div_le_div_iff₀ (by linarith : 0 < (n : ℝ)) (by linarith : 0 < (m : ℝ))).mp h
  have hp : (n : ℝ) ^ m ≤ (m : ℝ) ^ n := by
    apply (Real.log_le_log_iff (pow_pos (by linarith) _) (pow_pos (by linarith) _)).mp
    rw [Real.log_pow, Real.log_pow]
    linarith
  exact_mod_cast hp

/-- Three entries pin down the fourth by an exact integer logarithm. -/
private theorem collision_forced_exponent (a b m n : ℕ) (ha : 2 ≤ a)
    (ham : a < m) (hmn : m ≤ n) (hnb : n < b)
    (heq : OMA.S_mse_3286093.L a b = OMA.S_mse_3286093.L m n) :
    b = Nat.log a (m ^ n) + 1 := by
  change a ^ b + b ^ a = m ^ n + n ^ m at heq
  have h1 := (collision_term_order a b m n ha ham hmn hnb heq).1
  have h2 := inner_power_order m n (by omega) hmn
  have hpos : 0 < b ^ a := Nat.pow_pos (by omega)
  have h3 : a ^ b < (m ^ n) * a :=
    calc
      a ^ b < (m ^ n) * 2 := by omega
      _ ≤ (m ^ n) * a := Nat.mul_le_mul_left _ ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  rw [pow_succ] at h3
  have hk : a ^ k < m ^ n := Nat.lt_of_mul_lt_mul_right h3
  rw [Nat.log_eq_of_pow_le_of_lt_pow hk.le h1]

private theorem base_separation {a b m n : ℕ} (ha : 2 ≤ a) (ham : a < m)
    (hmn : m ≤ n) (hb : 0 < b) (heq : L a b = L m n) :
    (a : ℝ) * (((b : ℝ) - n) * Real.log a - Real.log 2) < n * ((m : ℝ) - a) := by
  change a ^ b + b ^ a = m ^ n + n ^ m at heq
  have inner := inner_power_order m n (by omega) hmn
  have other : 0 < b ^ a := Nat.pow_pos hb
  have upper : a ^ b < 2 * m ^ n := by omega
  have ha' : 0 < (a : ℝ) := by positivity
  have ham' : (a : ℝ) < m := by exact_mod_cast ham
  have hm' := ha'.trans ham'
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have leading := Real.log_lt_log (pow_pos ha' b)
    (show (a : ℝ) ^ b < 2 * (m : ℝ) ^ n by exact_mod_cast upper)
  rw [Real.log_pow, Real.log_mul (by norm_num) (pow_ne_zero _ hm'.ne'), Real.log_pow] at leading
  nlinarith only [mul_lt_mul_of_pos_left leading ha', mul_lt_mul_of_pos_left (tangent a m ha' ham') hn']

private theorem clipped_gcd {left right modulus : ℕ} (hd : modulus ∣ left + right) :
    left.gcd modulus = right.gcd modulus := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((Nat.dvd_add_iff_right (Nat.gcd_dvd_left left modulus)).mpr
      ((Nat.gcd_dvd_right left modulus).trans hd)) (Nat.gcd_dvd_right left modulus)
  · exact Nat.dvd_gcd ((Nat.dvd_add_iff_left (Nat.gcd_dvd_left right modulus)).mpr
      ((Nat.gcd_dvd_right right modulus).trans hd)) (Nat.gcd_dvd_right right modulus)

private theorem aligned {first second third fourth : ℕ} (heq : first + second = third + fourth) :
    first.gcd (third.gcd fourth) = second.gcd (third.gcd fourth) ∧
    third.gcd (first.gcd second) = fourth.gcd (first.gcd second) := by
  constructor <;> apply clipped_gcd
  · rw [heq]
    exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · rw [← heq]
    exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem gap_from_larger {smaller larger : ℕ} (hle : smaller ≤ larger) (exponent : ℕ) :
    smaller ^ (exponent + 1) + (larger - smaller) * larger ^ exponent ≤ larger ^ (exponent + 1) := by
  rw [pow_succ', pow_succ']
  calc
    _ ≤ smaller * larger ^ exponent + (larger - smaller) * larger ^ exponent :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle exponent)) _
    _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le hle]

theorem shared_exponent_gap {a b m n divisor : ℕ} (hb : 0 < b) (hm : 0 < m)
    (hd : 2 ≤ divisor) (hdb : divisor ∣ b) (hdn : divisor ∣ n)
    (leading : m ^ n < a ^ b) (heq : L a b = L m n) :
    let outer := a ^ (b / divisor)
    let inner := m ^ (n / divisor)
    inner < outer ∧ (outer - inner) * outer ^ (divisor - 1) + b ^ a ≤ n ^ m ∧
      (m ^ n) ^ (divisor - 1) < (n ^ m) ^ divisor ∧ m ^ n < n ^ (2 * m) := by
  let outer := a ^ (b / divisor)
  let inner := m ^ (n / divisor)
  have outer_eq : outer ^ divisor = a ^ b := by simp only [outer, ← pow_mul, Nat.div_mul_cancel hdb]
  have inner_eq : inner ^ divisor = m ^ n := by simp only [inner, ← pow_mul, Nat.div_mul_cancel hdn]
  have lt_roots : inner < outer := by
    by_contra! hle
    have h := Nat.pow_le_pow_left hle divisor
    rw [outer_eq, inner_eq] at h
    omega
  have bound := gap_from_larger lt_roots.le (divisor - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ divisor), outer_eq, inner_eq] at bound
  change a ^ b + b ^ a = m ^ n + n ^ m at heq
  have budget : (outer - inner) * outer ^ (divisor - 1) + b ^ a ≤ n ^ m := by omega
  refine ⟨lt_roots, budget, ?_⟩
  have root_pos : 0 < inner := Nat.pow_pos hm
  have rest_pos : 0 < b ^ a := Nat.pow_pos hb
  have lower := Nat.pow_le_pow_left lt_roots.le (divisor - 1)
  have mult := Nat.mul_le_mul_right (outer ^ (divisor - 1)) (show 1 ≤ outer - inner by omega)
  rw [Nat.one_mul] at mult
  have small : inner ^ (divisor - 1) < n ^ m := by omega
  constructor
  · calc
      (m ^ n) ^ (divisor - 1) = (inner ^ divisor) ^ (divisor - 1) := by rw [inner_eq]
      _ = (inner ^ (divisor - 1)) ^ divisor := Nat.pow_right_comm _ _ _
      _ < (n ^ m) ^ divisor := Nat.pow_lt_pow_left small (by omega)
  · calc
      m ^ n = inner ^ divisor := inner_eq.symm
      _ ≤ inner ^ ((divisor - 1) * 2) := Nat.pow_le_pow_right root_pos (by omega)
      _ = (inner ^ (divisor - 1)) ^ 2 := pow_mul _ _ _
      _ < (n ^ m) ^ 2 := Nat.pow_lt_pow_left small (by decide)
      _ = n ^ (2 * m) := by rw [← pow_mul, Nat.mul_comm m 2]

private theorem ray_bound {m n scale : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ scale)
    (hray : scale * m ≤ n) (start : (scale * m) ^ 2 ≤ m ^ scale) : n ^ (2 * m) ≤ m ^ n := by
  have hbase : 3 ≤ scale * m := calc
    3 ≤ m := hm
    _ = 1 * m := by simp
    _ ≤ scale * m := Nat.mul_le_mul_right _ hk
  have hbase' : (3 : ℝ) ≤ (scale : ℝ) * m := by exact_mod_cast hbase
  have hray' : (scale : ℝ) * m ≤ n := by exact_mod_cast hray
  have ep : Real.exp 1 ≤ (scale : ℝ) * m := by linarith [Real.exp_one_lt_d9]
  have hx : 0 < (scale : ℝ) * m := by linarith
  have hn : 0 < (n : ℝ) := hx.trans_le hray'
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hk' : 0 < (scale : ℝ) := by exact_mod_cast (show 0 < scale by omega)
  have mono := Real.log_div_self_antitoneOn ep (ep.trans hray') hray'
  have ratio := (div_le_div_iff₀ hn hx).mp mono
  have initial := Real.log_le_log (pow_pos hx 2)
    (show ((scale : ℝ) * m) ^ 2 ≤ (m : ℝ) ^ scale by exact_mod_cast start)
  rw [Real.log_pow, Real.log_pow] at initial
  have logs : (2 * (m : ℝ)) * Real.log n ≤ n * Real.log m := by
    apply (mul_le_mul_iff_right₀ hk').mp
    calc
      _ = 2 * (Real.log n * ((scale : ℝ) * m)) := by ring
      _ ≤ 2 * (Real.log ((scale : ℝ) * m) * n) := mul_le_mul_of_nonneg_left ratio (by norm_num)
      _ = n * (2 * Real.log ((scale : ℝ) * m)) := by ring
      _ ≤ n * ((scale : ℝ) * Real.log m) := mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_ofNat] using initial) hn.le
      _ = _ := by ring
  have real_pow : (n : ℝ) ^ (2 * m) ≤ (m : ℝ) ^ n := by
    apply (Real.log_le_log_iff (pow_pos hn _) (pow_pos hm' _)).mp
    simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] using logs
  exact_mod_cast real_pow

theorem narrow_region {m n : ℕ} (hm : 3 ≤ m) (window : m ^ n < n ^ (2 * m)) :
    n < 5 * m ∧ (4 ≤ m → n < 4 * m) ∧ (9 ≤ m → n < 3 * m) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hray
    apply window.not_ge (ray_bound hm (by decide) hray ?_)
    have cube : 25 ≤ m ^ 3 := (by decide : 25 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hm 3)
    calc
      (5 * m) ^ 2 = 25 * m ^ 2 := by ring
      _ ≤ m ^ 3 * m ^ 2 := Nat.mul_le_mul_right _ cube
      _ = m ^ 5 := by ring
  · intro hm4
    by_contra! hray
    apply window.not_ge (ray_bound hm (by decide) hray ?_)
    have square : 16 ≤ m ^ 2 := Nat.pow_le_pow_left hm4 2
    calc
      (4 * m) ^ 2 = 16 * m ^ 2 := by ring
      _ ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_right _ square
      _ = m ^ 4 := by ring
  · intro hm9
    by_contra! hray
    apply window.not_ge (ray_bound hm (by decide) hray ?_)
    calc
      (3 * m) ^ 2 = 9 * m ^ 2 := by ring
      _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hm9
      _ = m ^ 3 := by ring

private theorem exclude_nested (h₁ : H1) (h₂ : H2) {a b m n : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (ham : a < m) (hmn : m ≤ n) (heq : L a b = L m n) : False := by
  have he : a ^ b + b ^ a = m ^ n + n ^ m := heq
  have hnb : n < b := by
    by_contra! hle
    have first := (Nat.pow_lt_pow_left ham (by omega : b ≠ 0)).trans_le
      (Nat.pow_le_pow_right (by omega : 0 < m) hle)
    have second := (Nat.pow_le_pow_left hle a).trans (Nat.pow_le_pow_right (by omega : 0 < n) ham.le)
    omega
  have pin := collision_forced_exponent a b m n ha ham hmn hnb heq
  have sep := base_separation ha ham hmn (by omega) heq
  have congruences := aligned he
  by_cases cop : b.Coprime n
  · have obligation := h₁ a m n ha ham hmn
    dsimp only at obligation
    rw [← pin] at obligation
    exact obligation hnb cop sep congruences.1 congruences.2 heq
  · have positive := Nat.gcd_pos_of_pos_left n (by omega : 0 < b)
    change b.gcd n ≠ 1 at cop
    have divisor : 2 ≤ b.gcd n := by omega
    have leading := (collision_term_order a b m n ha ham hmn hnb he).1
    obtain ⟨roots, budget, byDivisor, square⟩ := shared_exponent_gap (by omega) (by omega) divisor
      (Nat.gcd_dvd_left b n) (Nat.gcd_dvd_right b n) leading heq
    obtain ⟨five, four, three⟩ := narrow_region (by omega) square
    have obligation := h₂ a m n ha ham hmn
    dsimp only at obligation
    rw [← pin] at obligation
    exact obligation hnb divisor roots budget byDivisor five four three sep congruences.1 congruences.2 heq

private theorem sorted_unique (h₁ : H1) (h₂ : H2) {a b m n : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hm : 2 ≤ m) (hmn : m ≤ n) (heq : L a b = L m n) : a = m ∧ b = n := by
  rcases lt_trichotomy a m with less | rfl | greater
  · exact (exclude_nested h₁ h₂ ha hab less hmn heq).elim
  · have mono : StrictMono (L a) := by
      intro x y hxy
      exact Nat.add_lt_add_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hxy) (Nat.pow_le_pow_left hxy.le a)
    exact ⟨rfl, mono.injective heq⟩
  · exact (exclude_nested h₁ h₂ hm hmn greater hab heq.symm).elim

private theorem normalize (a b : ℕ) : L (min a b) (max a b) = L a b := by
  rcases le_total a b with hab | hba
  · simp [min_eq_left hab, max_eq_right hab]
  · simp [min_eq_right hba, max_eq_left hba, L, Nat.add_comm]

theorem main : H1 → H2 → type_of% @OMA.S_mse_3286093.main := by
  intro h₁ h₂ a b m n ha hb hm hn heq
  have sorted := (normalize a b).trans (heq.trans (normalize m n).symm)
  obtain ⟨small, large⟩ := sorted_unique h₁ h₂ (by omega) (by omega) (by omega) (by omega) sorted
  omega

end Assembly

end OMA.R_mse_3286093_R2
