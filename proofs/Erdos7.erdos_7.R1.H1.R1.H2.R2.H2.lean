import OMAReductions.R_Erdos7_erdos_7_R1_H1_R1_H2_R2
import Mathlib

/-!
# Hough--Nielsen via the distortion method (BBMST Theorems 3.1 and 3.2, `δ = 1/4`)

The distortion estimate below is from Erdos7.erdos_7.R1.H1.R1.H2.R1.H1
(@prathameshnium). The numerical argument that follows uses upward rounding
for the primes below `27720` and a telescoping bound for the remaining primes
in blocks of length `2310`.

Write `Q = lcm D = ∏ pᵢ^{aᵢ}` and identify `ℤ/Q` with `∏ ℤ/pᵢ^{aᵢ}` (Chinese remainder theorem),
processing the primes from the smallest up. A modulus `d` is handled at the stage of its largest
prime `q`: it covers the new coordinate `y` over the earlier coordinates `x` when
`pⱼ^{vⱼ(d)} ∣ xⱼ - r d` for the smaller primes and `q^{v_q(d)} ∣ y - r d`.

* **Distorted measure** (Part 1). Over each `x`, with covered proportion `α`, covered points get
  weight `0` if `α < 1/4` and `(4/3)(α - 1/4)/α` otherwise, uncovered points `1/(1-α)` resp. `4/3`.
  The weights average to `1`, are at most `4/3`, and the covered mass `α·w_c` is at most
  `min(α, (4/3)α²)`. A union bound over the stages shows that if the total covered mass is `< 1`,
  some point is never covered.
* **Cylinders** (Part 2). A residue condition modulo `p^e` on a coordinate has distorted
  probability at most `4/(3p^e)` (`e ≥ 1`), so a cylinder has probability at most the product.
* **Moments** (Part 3). `E[α] ≤ Σ_d ρ(d)/q^{v_q d}` and `E[α²] ≤ Σ_{d,d'} ρ(d ∨ d')/q^{v_q d + v_q d'}`;
  distinct moduli inject into exponent vectors.
* **Sums** (Part 4). The exponent-box sums factor over the primes and are bounded by the geometric
  series `Σ_{b ≥ 1} p^{-b} = 1/(p-1)`, `1 + (4/3)Σ_{b≥1} p^{-b} = 1 + 4/(3(p-1))` and
  `1 + (4/3)Σ_{(b,b') ≠ 0} p^{-max(b,b')} = 1 + 4(3p-1)/(3(p-1)²)`, exactly the fold of the statement.
* **Bridge** (Part 5). The stages come from `D`; an uncovered point gives `z` by the Chinese
  remainder theorem with `d ∤ z - r d` for all `d ∈ D`.

Only `1 < d` is used from the hypothesis on `D`.
-/

/- Part 1: the distorted measure, built one coordinate at a time, and the union bound. -/

namespace E7H1

open Classical

noncomputable section

/-- A stage: coordinate range `N`, and which values `y` of the new coordinate are covered,
given the earlier coordinates `x` (latest first). -/
structure Stage where
  N : ℕ
  cov : List ℕ → ℕ → Prop

/-- Covered proportion of the fibre over `x`. -/
def alpha (S : Stage) (x : List ℕ) : ℚ :=
  (((Finset.range S.N).filter (fun y => S.cov x y)).card : ℚ) / S.N

/-- Weight of a covered point (distortion `δ = 1/4`). -/
def wc (a : ℚ) : ℚ := if a < 1 / 4 then 0 else 4 / 3 * (a - 1 / 4) / a

/-- Weight of an uncovered point. -/
def wu (a : ℚ) : ℚ := if a < 1 / 4 then 1 / (1 - a) else 4 / 3

def wt (S : Stage) (x : List ℕ) (y : ℕ) : ℚ :=
  if S.cov x y then wc (alpha S x) else wu (alpha S x)

/-- Average over the new coordinate with the distorted weights. -/
def avg (S : Stage) (x : List ℕ) (F : List ℕ → ℚ) : ℚ :=
  (∑ y ∈ Finset.range S.N, wt S x y * F (y :: x)) / S.N

/-- Distorted expectation; the list holds the stages latest first. -/
def E : List Stage → (List ℕ → ℚ) → ℚ
  | [], F => F []
  | S :: L, F => E L (fun x => avg S x F)

/-- Points of the product box. -/
def box : List Stage → List ℕ → Prop
  | [], x => x = []
  | _ :: _, [] => False
  | S :: L, y :: x => y < S.N ∧ box L x

/-- Covered at some stage. -/
def covAny : List Stage → List ℕ → Prop
  | [], _ => False
  | _ :: _, [] => False
  | S :: L, y :: x => S.cov x y ∨ covAny L x

def ind (P : Prop) : ℚ := if P then 1 else 0

lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num

lemma ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma alpha_nonneg (S : Stage) (x : List ℕ) : 0 ≤ alpha S x := by
  unfold alpha; positivity

lemma alpha_le_one (S : Stage) (x : List ℕ) : alpha S x ≤ 1 := by
  unfold alpha
  rcases Nat.eq_zero_or_pos S.N with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    have := Finset.card_filter_le (Finset.range S.N) (fun y => S.cov x y)
    rw [Finset.card_range] at this
    exact_mod_cast this

lemma wc_nonneg {a : ℚ} (_h0 : 0 ≤ a) : 0 ≤ wc a := by
  unfold wc; split_ifs with h
  · exact le_refl _
  · push Not at h
    have : 0 < a := by linarith
    have : 0 ≤ a - 1 / 4 := by linarith
    positivity

lemma wu_nonneg {a : ℚ} (_h1 : a ≤ 1) : 0 ≤ wu a := by
  unfold wu; split_ifs with h
  · have : 0 < 1 - a := by linarith
    positivity
  · norm_num

lemma wc_le {a : ℚ} (_h0 : 0 ≤ a) : wc a ≤ 4 / 3 := by
  unfold wc; split_ifs with h
  · norm_num
  · push Not at h
    have ha : 0 < a := by linarith
    rw [div_le_iff₀ ha]; linarith

lemma wu_le {a : ℚ} : wu a ≤ 4 / 3 := by
  unfold wu; split_ifs with h
  · by_cases h0 : 1 - a ≤ 0
    · have : 1 / (1 - a) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) h0
      linarith
    · push Not at h0
      rw [div_le_iff₀ h0]; linarith
  · exact le_refl _

lemma balance {a : ℚ} (_h0 : 0 ≤ a) (_h1 : a ≤ 1) : a * wc a + (1 - a) * wu a = 1 := by
  unfold wc wu; split_ifs with h
  · have : 1 - a ≠ 0 := by linarith
    field_simp
    ring
  · push Not at h
    have : a ≠ 0 := by linarith
    field_simp
    ring

lemma cmass_le_a {a : ℚ} (h0 : 0 ≤ a) (_h1 : a ≤ 1) : a * wc a ≤ a := by
  unfold wc; split_ifs with h
  · simp [h0]
  · push Not at h
    have ha : a ≠ 0 := by linarith
    have : a * (4 / 3 * (a - 1 / 4) / a) = 4 / 3 * (a - 1 / 4) := by field_simp
    rw [this]; linarith

lemma cmass_le_sq {a : ℚ} (_h0 : 0 ≤ a) : a * wc a ≤ 4 / 3 * a ^ 2 := by
  unfold wc; split_ifs with h
  · simp; positivity
  · push Not at h
    have ha : a ≠ 0 := by linarith
    have : a * (4 / 3 * (a - 1 / 4) / a) = 4 / 3 * (a - 1 / 4) := by field_simp
    rw [this]; nlinarith [sq_nonneg (a - 1 / 2)]

lemma wt_nonneg (S : Stage) (x : List ℕ) (y : ℕ) : 0 ≤ wt S x y := by
  unfold wt; split_ifs
  · exact wc_nonneg (alpha_nonneg S x)
  · exact wu_nonneg (alpha_le_one S x)

lemma wt_le (S : Stage) (x : List ℕ) (y : ℕ) : wt S x y ≤ 4 / 3 := by
  unfold wt; split_ifs
  · exact wc_le (alpha_nonneg S x)
  · exact wu_le

lemma sum_ind (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ y ∈ s, ind (P y) = ((s.filter P).card : ℚ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  unfold ind
  split_ifs <;> simp_all

lemma ind_or_le (P Q : Prop) : ind (P ∨ Q) ≤ ind Q + ind P := by
  unfold ind
  by_cases hP : P <;> by_cases hQ : Q <;> norm_num [hP, hQ]

/-- The weights average to one. -/
lemma sum_wt (S : Stage) (hN : 0 < S.N) (x : List ℕ) :
    (∑ y ∈ Finset.range S.N, wt S x y) / S.N = 1 := by
  set c := ((Finset.range S.N).filter (fun y => S.cov x y)).card with hc
  have hsplit : ∑ y ∈ Finset.range S.N, wt S x y =
      c * wc (alpha S x) + (S.N - c) * wu (alpha S x) := by
    have hw : ∀ y ∈ Finset.range S.N, wt S x y =
        wu (alpha S x) + ind (S.cov x y) * (wc (alpha S x) - wu (alpha S x)) := by
      intro y _; unfold wt ind; split_ifs <;> ring
    rw [Finset.sum_congr rfl hw, Finset.sum_add_distrib, ← Finset.sum_mul, sum_ind,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hc]
    ring
  have hNq : (0 : ℚ) < S.N := by exact_mod_cast hN
  have ha : alpha S x = c / S.N := rfl
  rw [hsplit]
  have hb := balance (alpha_nonneg S x) (alpha_le_one S x)
  rw [ha] at hb ⊢
  field_simp at hb ⊢
  linarith [hb]

lemma avg_tail (S : Stage) (hN : 0 < S.N) (x : List ℕ) (G : List ℕ → ℚ) :
    avg S x (fun z => G z.tail) = G x := by
  unfold avg
  simp only [List.tail_cons]
  rw [← Finset.sum_mul, mul_div_right_comm, sum_wt S hN x, one_mul]

lemma avg_cov (S : Stage) (x : List ℕ) (F : List ℕ → ℚ) (hF : ∀ y, F (y :: x) = ind (S.cov x y)) :
    avg S x F = alpha S x * wc (alpha S x) := by
  unfold avg
  have : ∀ y ∈ Finset.range S.N, wt S x y * F (y :: x) = wc (alpha S x) * ind (S.cov x y) := by
    intro y _; rw [hF]; unfold wt ind; split_ifs <;> simp
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, sum_ind]
  unfold alpha
  ring

lemma avg_mono (S : Stage) (x : List ℕ) {F G : List ℕ → ℚ}
    (h : ∀ y < S.N, F (y :: x) ≤ G (y :: x)) : avg S x F ≤ avg S x G := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro y hy
  exact mul_le_mul_of_nonneg_left (h y (Finset.mem_range.mp hy)) (wt_nonneg S x y)

lemma avg_add (S : Stage) (x : List ℕ) (F G : List ℕ → ℚ) :
    avg S x (fun z => F z + G z) = avg S x F + avg S x G := by
  unfold avg
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro y _; ring

lemma avg_smul (S : Stage) (x : List ℕ) (c : ℚ) (F : List ℕ → ℚ) :
    avg S x (fun z => c * F z) = c * avg S x F := by
  unfold avg
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro y _; ring

lemma E_mono : ∀ (L : List Stage) {F G : List ℕ → ℚ},
    (∀ x, box L x → F x ≤ G x) → E L F ≤ E L G
  | [], F, G, h => h [] rfl
  | S :: L, F, G, h => by
    apply E_mono L
    intro x hx
    apply avg_mono
    intro y hy
    exact h (y :: x) ⟨hy, hx⟩

lemma E_add : ∀ (L : List Stage) (F G : List ℕ → ℚ),
    E L (fun x => F x + G x) = E L F + E L G
  | [], F, G => rfl
  | S :: L, F, G => by
    show E L (fun x => avg S x (fun z => F z + G z)) = E L _ + E L _
    rw [← E_add L]
    simp only [avg_add]

lemma E_smul : ∀ (L : List Stage) (c : ℚ) (F : List ℕ → ℚ),
    E L (fun x => c * F x) = c * E L F
  | [], c, F => rfl
  | S :: L, c, F => by
    show E L (fun x => avg S x (fun z => c * F z)) = c * E L _
    rw [← E_smul L]
    simp only [avg_smul]

lemma E_const : ∀ (L : List Stage), (∀ S ∈ L, 0 < S.N) → ∀ c : ℚ, E L (fun _ => c) = c
  | [], _, c => rfl
  | S :: L, hL, c => by
    show E L (fun x => avg S x (fun _ => c)) = c
    have h2 : (fun x => avg S x (fun _ => c)) = fun _ => c := by
      funext x; exact avg_tail S (hL S List.mem_cons_self) x (fun _ => c)
    rw [h2]
    exact E_const L (fun T hT => hL T (List.mem_cons_of_mem _ hT)) c

/-- Covered mass of a stage, as a function of the earlier coordinates. -/
def cm (S : Stage) (x : List ℕ) : ℚ := alpha S x * wc (alpha S x)

/-- The union bound over the stages. -/
def budget : List Stage → ℚ
  | [] => 0
  | S :: L => budget L + E L (cm S)

lemma E_covAny_le : ∀ (L : List Stage), (∀ S ∈ L, 0 < S.N) →
    E L (fun x => ind (covAny L x)) ≤ budget L
  | [], _ => by simp [E, covAny, ind, budget]
  | S :: L, hL => by
    have hN : 0 < S.N := hL S List.mem_cons_self
    have hL' : ∀ T ∈ L, 0 < T.N := fun T hT => hL T (List.mem_cons_of_mem _ hT)
    show E L (fun x => avg S x (fun z => ind (covAny (S :: L) z))) ≤ budget L + E L (cm S)
    have hpt : ∀ x, avg S x (fun z => ind (covAny (S :: L) z)) ≤
        ind (covAny L x) + cm S x := by
      intro x
      have h1 : avg S x (fun z => ind (covAny (S :: L) z)) ≤
          avg S x (fun z => ind (covAny L z.tail) + ind (S.cov x z.head!)) := by
        apply avg_mono
        intro y _
        exact ind_or_le _ _
      rw [avg_add, avg_tail S hN x (fun z => ind (covAny L z)),
        avg_cov S x (fun z => ind (S.cov x z.head!)) (fun y => rfl)] at h1
      exact h1
    calc E L (fun x => avg S x (fun z => ind (covAny (S :: L) z)))
        ≤ E L (fun x => ind (covAny L x) + cm S x) := E_mono L (fun x _ => hpt x)
      _ = E L (fun x => ind (covAny L x)) + E L (cm S) := E_add L _ _
      _ ≤ budget L + E L (cm S) := by linarith [E_covAny_le L hL']

/-- If the budget is below one, some point of the box is never covered. -/
theorem exists_uncovered (L : List Stage) (hL : ∀ S ∈ L, 0 < S.N) (hb : budget L < 1) :
    ∃ x, box L x ∧ ¬ covAny L x := by
  by_contra hcon
  push Not at hcon
  have h1 : E L (fun _ => (1 : ℚ)) ≤ E L (fun x => ind (covAny L x)) := by
    apply E_mono L
    intro x hx
    simp [ind, hcon x hx]
  rw [E_const L hL] at h1
  linarith [E_covAny_le L hL]

end

end E7H1

/- Part 2: cylinder bound and the covered-proportion bound. -/

namespace E7H1

open Classical

noncomputable section

lemma avg_congr (S : Stage) (x : List ℕ) {F G : List ℕ → ℚ}
    (h : ∀ y < S.N, F (y :: x) = G (y :: x)) : avg S x F = avg S x G :=
  le_antisymm (avg_mono S x fun y hy => (h y hy).le) (avg_mono S x fun y hy => (h y hy).ge)

lemma count_le (N μ : ℕ) (c : ℤ) (hd : μ ∣ N) :
    ((Finset.range N).filter (fun y : ℕ => (μ : ℤ) ∣ (y : ℤ) - c)).card ≤ N / μ := by
  rw [← Finset.card_range (N / μ)]
  apply Finset.card_le_card_of_injOn (fun y => y / μ)
  · intro y hy
    have hy' : y < N ∧ (μ : ℤ) ∣ (y : ℤ) - c := by simpa using hy
    simpa using Nat.div_lt_div_of_lt_of_dvd hd hy'.1
  · intro y1 hy1 y2 hy2 heq
    have h1 : y1 < N ∧ (μ : ℤ) ∣ (y1 : ℤ) - c := by simpa using hy1
    have h2 : y2 < N ∧ (μ : ℤ) ∣ (y2 : ℤ) - c := by simpa using hy2
    simp only at heq
    have h : (μ : ℤ) ∣ (y1 : ℤ) - y2 := by
      have := dvd_sub h1.2 h2.2; simpa using this
    have hm : y2 % μ = y1 % μ := (Nat.modEq_iff_dvd).2 h
    rw [← Nat.div_add_mod y1 μ, ← Nat.div_add_mod y2 μ, heq, hm]

def rf (μ : ℕ) : ℚ := if μ = 1 then 1 else 4 / (3 * μ)

lemma rf_nonneg (μ : ℕ) : 0 ≤ rf μ := by unfold rf; split_ifs <;> positivity

lemma avg_cyl_le (S : Stage) (hN : 0 < S.N) (x : List ℕ) (μ : ℕ) (c : ℤ) (hμ : 0 < μ)
    (hd : μ ∣ S.N) (g : ℚ) (hg : 0 ≤ g) :
    avg S x (fun z => ind ((μ : ℤ) ∣ (z.head! : ℤ) - c) * g) ≤ rf μ * g := by
  by_cases h1 : μ = 1
  · subst h1
    have : avg S x (fun z => ind (((1 : ℕ) : ℤ) ∣ (z.head! : ℤ) - c) * g) =
        avg S x (fun _ => g) := by
      apply avg_congr; intro y _; simp [ind]
    have h2 : avg S x (fun _ => g) = g := avg_tail S hN x (fun _ => g)
    rw [this, h2]
    simp [rf]
  · have hNq : (0 : ℚ) < S.N := by exact_mod_cast hN
    have hμq : (0 : ℚ) < μ := by exact_mod_cast hμ
    unfold avg
    simp only [List.head!_cons]
    have hle : ∑ y ∈ Finset.range S.N, wt S x y * (ind ((μ : ℤ) ∣ (y : ℤ) - c) * g) ≤
        ∑ y ∈ Finset.range S.N, 4 / 3 * g * ind ((μ : ℤ) ∣ (y : ℤ) - c) := by
      apply Finset.sum_le_sum
      intro y _
      calc wt S x y * (ind ((μ : ℤ) ∣ (y : ℤ) - c) * g)
          ≤ 4 / 3 * (ind ((μ : ℤ) ∣ (y : ℤ) - c) * g) :=
            mul_le_mul_of_nonneg_right (wt_le S x y) (mul_nonneg (ind_nonneg _) hg)
        _ = _ := by ring
    rw [← Finset.mul_sum] at hle
    have hcnt : ∑ y ∈ Finset.range S.N, ind ((μ : ℤ) ∣ (y : ℤ) - c) ≤ (S.N : ℚ) / μ := by
      rw [sum_ind]
      have := count_le S.N μ c hd
      rw [← Nat.cast_div hd (by exact_mod_cast hμ.ne')]
      exact_mod_cast this
    rw [div_le_iff₀ hNq]
    calc _ ≤ 4 / 3 * g * ∑ y ∈ Finset.range S.N, ind ((μ : ℤ) ∣ (y : ℤ) - c) := hle
      _ ≤ 4 / 3 * g * ((S.N : ℚ) / μ) := by
          apply mul_le_mul_of_nonneg_left hcnt; positivity
      _ = rf μ * g * S.N := by
          unfold rf; rw [if_neg h1]; field_simp

/-- Cylinder: a (modulus, residue) pair per coordinate, latest first. -/
def cyl : List (ℕ × ℤ) → List ℕ → Prop
  | [], [] => True
  | (μ, c) :: K, y :: x => (μ : ℤ) ∣ (y : ℤ) - c ∧ cyl K x
  | _, _ => False

def rho : List (ℕ × ℤ) → ℚ
  | [] => 1
  | (μ, _) :: K => rf μ * rho K

lemma rho_nonneg : ∀ K : List (ℕ × ℤ), 0 ≤ rho K
  | [] => by simp [rho]
  | (μ, _) :: K => by simp only [rho]; exact mul_nonneg (rf_nonneg μ) (rho_nonneg K)

def compat : List Stage → List (ℕ × ℤ) → Prop
  | [], [] => True
  | S :: L, (μ, _) :: K => 0 < μ ∧ μ ∣ S.N ∧ 0 < S.N ∧ compat L K
  | _, _ => False

lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  unfold ind; split_ifs <;> simp_all

theorem E_cyl : ∀ (L : List Stage) (K : List (ℕ × ℤ)), compat L K →
    E L (fun x => ind (cyl K x)) ≤ rho K
  | [], [], _ => by simp [E, cyl, ind, rho]
  | [], _ :: _, h => absurd h (by simp [compat])
  | _ :: _, [], h => absurd h (by simp [compat])
  | S :: L, (μ, c) :: K, h => by
    obtain ⟨hμ, hd, hN, hc⟩ := h
    show E L (fun x => avg S x (fun z => ind (cyl ((μ, c) :: K) z))) ≤ rf μ * rho K
    have hpt : ∀ x, avg S x (fun z => ind (cyl ((μ, c) :: K) z)) ≤ rf μ * ind (cyl K x) := by
      intro x
      have : avg S x (fun z => ind (cyl ((μ, c) :: K) z)) =
          avg S x (fun z => ind ((μ : ℤ) ∣ (z.head! : ℤ) - c) * ind (cyl K x)) := by
        apply avg_congr; intro y _
        simp only [cyl, List.head!_cons, ind_and]
      rw [this]
      exact avg_cyl_le S hN x μ c hμ hd _ (ind_nonneg _)
    calc _ ≤ E L (fun x => rf μ * ind (cyl K x)) := E_mono L (fun x _ => hpt x)
      _ = rf μ * E L (fun x => ind (cyl K x)) := E_smul L _ _
      _ ≤ rf μ * rho K := mul_le_mul_of_nonneg_left (E_cyl L K hc) (rf_nonneg μ)

/-- Componentwise the finer of two constraints (for prime powers one divides the other). -/
def mx (K K' : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  List.zipWith (fun a b => if b.1 ∣ a.1 then a else b) K K'

lemma cyl_mx : ∀ (x : List ℕ) (K K' : List (ℕ × ℤ)), cyl K x → cyl K' x → cyl (mx K K') x
  | [], [], [], _, _ => by simp [mx, cyl]
  | [], (_, _) :: _, _, h, _ => by simp [cyl] at h
  | [], [], (_, _) :: _, _, h' => by simp [cyl] at h'
  | _ :: _, [], _, h, _ => by simp [cyl] at h
  | _ :: _, (_, _) :: _, [], _, h' => by simp [cyl] at h'
  | y :: x, (μ, c) :: K, (μ', c') :: K', h, h' => by
    simp only [cyl] at h h'
    have IH := cyl_mx x K K' h.2 h'.2
    by_cases hd : μ' ∣ μ
    · have e : mx ((μ, c) :: K) ((μ', c') :: K') = (μ, c) :: mx K K' := by simp [mx, hd]
      rw [e]; exact ⟨h.1, IH⟩
    · have e : mx ((μ, c) :: K) ((μ', c') :: K') = (μ', c') :: mx K K' := by simp [mx, hd]
      rw [e]; exact ⟨h'.1, IH⟩

/-- The covered proportion is at most the sum of the active constraint densities. -/
lemma alpha_le {ι : Type*} (S : Stage) (hN : 0 < S.N) (T : Finset ι) (pre : ι → List ℕ → Prop)
    (μ : ι → ℕ) (c : ι → ℤ)
    (hcov : ∀ x y, S.cov x y → ∃ k ∈ T, pre k x ∧ (μ k : ℤ) ∣ (y : ℤ) - c k)
    (hμ : ∀ k ∈ T, 0 < μ k ∧ μ k ∣ S.N) (x : List ℕ) :
    alpha S x ≤ ∑ k ∈ T, ind (pre k x) / μ k := by
  have hNq : (0 : ℚ) < S.N := by exact_mod_cast hN
  have hsub : (Finset.range S.N).filter (fun y => S.cov x y) ⊆
      T.biUnion (fun k => (Finset.range S.N).filter
        (fun y : ℕ => pre k x ∧ (μ k : ℤ) ∣ (y : ℤ) - c k)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨k, hk, hp, hdv⟩ := hcov x y hy.2
    rw [Finset.mem_biUnion]
    exact ⟨k, hk, Finset.mem_filter.2 ⟨hy.1, hp, hdv⟩⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ k ∈ T, ((((Finset.range S.N).filter
        (fun y : ℕ => pre k x ∧ (μ k : ℤ) ∣ (y : ℤ) - c k)).card : ℕ) : ℚ) ≤
        ind (pre k x) * (S.N / μ k) := by
    intro k hk
    obtain ⟨hμk, hdk⟩ := hμ k hk
    by_cases hp : pre k x
    · have : (Finset.range S.N).filter (fun y : ℕ => pre k x ∧ (μ k : ℤ) ∣ (y : ℤ) - c k) =
          (Finset.range S.N).filter (fun y : ℕ => (μ k : ℤ) ∣ (y : ℤ) - c k) := by
        apply Finset.filter_congr; intro y _; simp [hp]
      rw [this, ind, if_pos hp, one_mul, ← Nat.cast_div hdk (by exact_mod_cast hμk.ne')]
      exact_mod_cast count_le S.N (μ k) (c k) hdk
    · have : (Finset.range S.N).filter (fun y : ℕ => pre k x ∧ (μ k : ℤ) ∣ (y : ℤ) - c k) = ∅ := by
        apply Finset.filter_false_of_mem; intro y _; simp [hp]
      rw [this, ind, if_neg hp]; simp
  unfold alpha
  rw [div_le_iff₀ hNq, Finset.sum_mul]
  have hc' : (((Finset.range S.N).filter (fun y => S.cov x y)).card : ℚ) ≤
      ∑ k ∈ T, ((((Finset.range S.N).filter
        (fun y : ℕ => pre k x ∧ (μ k : ℤ) ∣ (y : ℤ) - c k)).card : ℕ) : ℚ) := by
    exact_mod_cast hc
  refine hc'.trans (Finset.sum_le_sum fun k hk => (hterm k hk).trans (le_of_eq ?_))
  have := (hμ k hk).1
  field_simp

end

end E7H1

/- Part 3: first and second moment bounds for a stage. -/

namespace E7H1

open Classical

noncomputable section

lemma E_zero : ∀ L : List Stage, E L (fun _ => 0) = 0
  | [] => rfl
  | S :: L => by
    show E L (fun x => avg S x (fun _ => 0)) = 0
    have : (fun x => avg S x (fun _ => (0 : ℚ))) = fun _ => 0 := by
      funext x; simp [avg]
    rw [this]; exact E_zero L

lemma E_sum {ι : Type*} (L : List Stage) (T : Finset ι) (F : ι → List ℕ → ℚ) :
    E L (fun x => ∑ k ∈ T, F k x) = ∑ k ∈ T, E L (F k) := by
  refine Finset.induction_on T ?_ ?_
  · simp only [Finset.sum_empty]; exact E_zero L
  · intro a s ha ih
    simp only [Finset.sum_insert ha]
    rw [← ih]
    exact E_add L (F a) (fun x => ∑ k ∈ s, F k x)

lemma compat_mx : ∀ (L : List Stage) (K K' : List (ℕ × ℤ)),
    compat L K → compat L K' → compat L (mx K K')
  | [], [], [], _, _ => by simp [mx, compat]
  | [], (_, _) :: _, _, h, _ => by simp [compat] at h
  | [], [], (_, _) :: _, _, h => by simp [compat] at h
  | _ :: _, [], _, h, _ => by simp [compat] at h
  | _ :: _, (_, _) :: _, [], _, h => by simp [compat] at h
  | S :: L, (μ, c) :: K, (μ', c') :: K', h, h' => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨h1', h2', h3', h4'⟩ := h'
    have IH := compat_mx L K K' h4 h4'
    by_cases hd : μ' ∣ μ
    · have e : mx ((μ, c) :: K) ((μ', c') :: K') = (μ, c) :: mx K K' := by simp [mx, hd]
      rw [e]; exact ⟨h1, h2, h3, IH⟩
    · have e : mx ((μ, c) :: K) ((μ', c') :: K') = (μ', c') :: mx K K' := by simp [mx, hd]
      rw [e]; exact ⟨h1', h2', h3', IH⟩

/-- Moment bound for the covered mass of one stage. -/
theorem E_cm_le {ι : Type*} (S : Stage) (hN : 0 < S.N) (L : List Stage) (T : Finset ι)
    (pre : ι → List (ℕ × ℤ)) (μ : ι → ℕ) (c : ι → ℤ)
    (hcov : ∀ x y, S.cov x y → ∃ k ∈ T, cyl (pre k) x ∧ (μ k : ℤ) ∣ (y : ℤ) - c k)
    (hμ : ∀ k ∈ T, 0 < μ k ∧ μ k ∣ S.N)
    (hc : ∀ k ∈ T, compat L (pre k)) :
    E L (cm S) ≤ min (∑ k ∈ T, rho (pre k) / μ k)
      (4 / 3 * ∑ k ∈ T, ∑ k' ∈ T, rho (mx (pre k) (pre k')) / (μ k * μ k')) := by
  have hA : ∀ x, alpha S x ≤ ∑ k ∈ T, ind (cyl (pre k) x) / μ k := fun x =>
    alpha_le S hN T (fun k x => cyl (pre k) x) μ c hcov hμ x
  have hμq : ∀ k ∈ T, (0 : ℚ) < μ k := fun k hk => by exact_mod_cast (hμ k hk).1
  apply le_min
  · calc E L (cm S) ≤ E L (fun x => ∑ k ∈ T, (μ k : ℚ)⁻¹ * ind (cyl (pre k) x)) := by
          apply E_mono L; intro x _
          refine (cmass_le_a (alpha_nonneg S x) (alpha_le_one S x)).trans ((hA x).trans ?_)
          apply le_of_eq; apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ k ∈ T, (μ k : ℚ)⁻¹ * E L (fun x => ind (cyl (pre k) x)) := by
          rw [E_sum]; apply Finset.sum_congr rfl; intro k _; exact E_smul L _ _
      _ ≤ ∑ k ∈ T, rho (pre k) / μ k := by
          apply Finset.sum_le_sum; intro k hk
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (E_cyl L _ (hc k hk)) (inv_nonneg.2 (hμq k hk).le)
  · have hpt : ∀ x, cm S x ≤ 4 / 3 * ∑ k ∈ T, ∑ k' ∈ T,
        (μ k * μ k' : ℚ)⁻¹ * ind (cyl (mx (pre k) (pre k')) x) := by
      intro x
      refine (cmass_le_sq (alpha_nonneg S x)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have h2 : alpha S x ^ 2 ≤ (∑ k ∈ T, ind (cyl (pre k) x) / μ k) ^ 2 :=
        pow_le_pow_left₀ (alpha_nonneg S x) (hA x) 2
      refine h2.trans ?_
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_le_sum; intro k hk
      apply Finset.sum_le_sum; intro k' hk'
      have hk0 := hμq k hk
      have hk0' := hμq k' hk'
      have hind : ind (cyl (pre k) x) * ind (cyl (pre k') x) ≤
          ind (cyl (mx (pre k) (pre k')) x) := by
        unfold ind
        by_cases h1 : cyl (pre k) x
        · by_cases h2 : cyl (pre k') x
          · rw [if_pos h1, if_pos h2, if_pos (cyl_mx x _ _ h1 h2)]; norm_num
          · rw [if_neg h2, mul_zero]; split_ifs <;> norm_num
        · rw [if_neg h1, zero_mul]; split_ifs <;> norm_num
      calc ind (cyl (pre k) x) / μ k * (ind (cyl (pre k') x) / μ k')
          = (μ k * μ k' : ℚ)⁻¹ * (ind (cyl (pre k) x) * ind (cyl (pre k') x)) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hind (by positivity)
    calc E L (cm S) ≤ E L (fun x => 4 / 3 * ∑ k ∈ T, ∑ k' ∈ T,
          (μ k * μ k' : ℚ)⁻¹ * ind (cyl (mx (pre k) (pre k')) x)) := E_mono L (fun x _ => hpt x)
      _ = 4 / 3 * ∑ k ∈ T, ∑ k' ∈ T,
          (μ k * μ k' : ℚ)⁻¹ * E L (fun x => ind (cyl (mx (pre k) (pre k')) x)) := by
          rw [E_smul, E_sum]; congr 1
          apply Finset.sum_congr rfl; intro k _
          rw [E_sum]; apply Finset.sum_congr rfl; intro k' _
          exact E_smul L _ _
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum; intro k hk
          apply Finset.sum_le_sum; intro k' hk'
          have hk0 := hμq k hk
          have hk0' := hμq k' hk'
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (E_cyl L _ (compat_mx L _ _ (hc k hk) (hc k' hk'))) (by positivity)

end

end E7H1

/- Part 4: exponent boxes and the geometric sums. -/

namespace E7H1

open Classical

noncomputable section

def boxE (a : ℕ → ℕ) : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | q :: qs => ((Finset.range (a q + 1)) ×ˢ boxE a qs).image (fun p => p.1 :: p.2)

def W1 : List ℕ → List ℕ → ℚ
  | q :: qs, b :: e => rf (q ^ b) * W1 qs e
  | _, _ => 1

def W2 : List ℕ → List ℕ → List ℕ → ℚ
  | q :: qs, b :: e, b' :: e' => rf (q ^ max b b') * W2 qs e e'
  | _, _, _ => 1

lemma W1_nonneg : ∀ (qs e : List ℕ), 0 ≤ W1 qs e
  | [], _ => by simp [W1]
  | _ :: _, [] => by simp [W1]
  | q :: qs, b :: e => by simp only [W1]; exact mul_nonneg (rf_nonneg _) (W1_nonneg qs e)

lemma W2_nonneg : ∀ (qs e e' : List ℕ), 0 ≤ W2 qs e e'
  | [], _, _ => by simp [W2]
  | _ :: _, [], _ => by simp [W2]
  | _ :: _, _ :: _, [] => by simp [W2]
  | q :: qs, b :: e, b' :: e' => by
    simp only [W2]; exact mul_nonneg (rf_nonneg _) (W2_nonneg qs e e')

lemma cons_injOn {s : Finset (ℕ × List ℕ)} :
    ∀ x ∈ s, ∀ y ∈ s, (fun p : ℕ × List ℕ => p.1 :: p.2) x = (fun p => p.1 :: p.2) y → x = y := by
  intro x _ y _ h
  obtain ⟨h1, h2⟩ := List.cons.inj h
  exact Prod.ext h1 h2

lemma sum_prod_mul {α β : Type*} (A : Finset α) (B : Finset β) (f : α → ℚ) (g : β → ℚ) :
    ∑ x ∈ A ×ˢ B, f x.1 * g x.2 = (∑ a ∈ A, f a) * (∑ b ∈ B, g b) := by
  rw [Finset.sum_product, Finset.sum_mul_sum]

lemma sum4 {α β : Type*} (A : Finset α) (B : Finset β) (f : α → α → ℚ) (g : β → β → ℚ) :
    ∑ x ∈ A ×ˢ B, ∑ y ∈ A ×ˢ B, f x.1 y.1 * g x.2 y.2 =
      (∑ a ∈ A, ∑ a' ∈ A, f a a') * (∑ b ∈ B, ∑ b' ∈ B, g b b') := by
  rw [Finset.sum_product, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_product, Finset.sum_mul_sum]

lemma sum_W1 (a : ℕ → ℕ) : ∀ qs : List ℕ,
    ∑ e ∈ boxE a qs, W1 qs e = (qs.map (fun q => ∑ b ∈ Finset.range (a q + 1), rf (q ^ b))).prod
  | [] => by simp [boxE, W1]
  | q :: qs => by
    simp only [boxE, List.map_cons, List.prod_cons]
    rw [Finset.sum_image cons_injOn]
    simp only [W1]
    rw [sum_prod_mul (f := fun b => rf (q ^ b)) (g := fun e => W1 qs e), sum_W1 a qs]

lemma sum_W2 (a : ℕ → ℕ) : ∀ qs : List ℕ,
    ∑ e ∈ boxE a qs, ∑ e' ∈ boxE a qs, W2 qs e e' =
      (qs.map (fun q => ∑ b ∈ Finset.range (a q + 1), ∑ b' ∈ Finset.range (a q + 1),
        rf (q ^ max b b'))).prod
  | [] => by simp [boxE, W2]
  | q :: qs => by
    simp only [boxE, List.map_cons, List.prod_cons]
    rw [Finset.sum_image cons_injOn]
    have : ∀ x ∈ Finset.range (a q + 1) ×ˢ boxE a qs,
        ∑ e' ∈ (Finset.range (a q + 1) ×ˢ boxE a qs).image (fun p => p.1 :: p.2),
          W2 (q :: qs) (x.1 :: x.2) e' =
        ∑ y ∈ Finset.range (a q + 1) ×ˢ boxE a qs, rf (q ^ max x.1 y.1) * W2 qs x.2 y.2 := by
      intro x _
      rw [Finset.sum_image cons_injOn]
      rfl
    rw [Finset.sum_congr rfl this,
      sum4 (f := fun b b' => rf (q ^ max b b')) (g := fun e e' => W2 qs e e'), sum_W2 a qs]

/-- Sum over a finite set injecting into a larger one, for nonnegative summands. -/
lemma sum_le_of_inj {ι κ : Type*} (T : Finset ι) (U : Finset κ) (φ : ι → κ)
    (hφ : ∀ i ∈ T, ∀ j ∈ T, φ i = φ j → i = j) (hU : ∀ i ∈ T, φ i ∈ U) (G : κ → ℚ)
    (hG : ∀ u ∈ U, 0 ≤ G u) : ∑ i ∈ T, G (φ i) ≤ ∑ u ∈ U, G u := by
  rw [← Finset.sum_image hφ]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    exact hU i hi
  · intro u hu _; exact hG u hu

/- Geometric sums, with `x = 1/q`. -/

lemma geom_closed (x : ℚ) (hx : x ≠ 1) : ∀ n : ℕ,
    ∑ b ∈ Finset.range n, x ^ b = (1 - x ^ n) / (1 - x)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, geom_closed x hx n]
    have : (1 : ℚ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    field_simp
    ring

lemma geom_le (x : ℚ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ b ∈ Finset.range n, x ^ b ≤ 1 / (1 - x) := by
  rw [geom_closed x h1.ne n]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have := pow_nonneg h0 n
  linarith

lemma sq_closed (x : ℚ) (hx : x ≠ 1) : ∀ n : ℕ,
    ∑ b ∈ Finset.range n, ∑ b' ∈ Finset.range n, x ^ max b b' =
      (1 + x - (2 * n + 1) * x ^ n + (2 * n - 1) * x ^ (n + 1)) / (1 - x) ^ 2
  | 0 => by simp
  | n + 1 => by
    have hrow : ∀ b ∈ Finset.range n, x ^ max b n = x ^ n := by
      intro b hb
      rw [max_eq_right (Finset.mem_range.1 hb).le]
    have hcol : ∀ b' ∈ Finset.range n, x ^ max n b' = x ^ n := by
      intro b' hb'
      rw [max_eq_left (Finset.mem_range.1 hb').le]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl
      (fun b _ => Finset.sum_range_succ (fun b' => x ^ max b b') n), Finset.sum_add_distrib,
      Finset.sum_congr rfl hrow, Finset.sum_congr rfl hcol, sq_closed x hx n]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, max_self]
    have : (1 : ℚ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    field_simp
    push_cast
    ring

lemma sq_le (x : ℚ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ b ∈ Finset.range n, ∑ b' ∈ Finset.range n, x ^ max b b' ≤ (1 + x) / (1 - x) ^ 2 := by
  rw [sq_closed x h1.ne n]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp := pow_nonneg h0 n
  have : x ^ (n + 1) = x ^ n * x := pow_succ x n
  rw [this]
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg hp h0, mul_nonneg (mul_nonneg hp h0) hn, mul_nonneg hp hn]

lemma rf_pow (q b : ℕ) (hq : 2 ≤ q) :
    rf (q ^ b) = 4 / 3 * (1 / (q : ℚ)) ^ b - 1 / 3 * (if b = 0 then 1 else 0) := by
  unfold rf
  by_cases hb : b = 0
  · subst hb; norm_num
  · have : q ^ b ≠ 1 := by
      intro h
      rcases (Nat.pow_eq_one.1 h) with h | h <;> omega
    rw [if_neg this, if_neg hb, mul_zero, sub_zero]
    push_cast
    rw [one_div_pow]
    ring

lemma sum_rf_le (q n : ℕ) (hq : 2 ≤ q) :
    ∑ b ∈ Finset.range (n + 1), rf (q ^ b) ≤ 1 + 4 / (3 * ((q : ℚ) - 1)) := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hx0 : 0 ≤ 1 / (q : ℚ) := by positivity
  have hx1 : 1 / (q : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  rw [Finset.sum_congr rfl (fun b _ => rf_pow q b hq), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_ite_eq' (Finset.range (n + 1)) 0]
  simp only [Finset.mem_range, Nat.succ_pos, if_true]
  have hg := geom_le (1 / (q : ℚ)) hx0 hx1 (n + 1)
  have e : 4 / 3 * (1 / (1 - 1 / (q : ℚ))) - 1 / 3 * 1 = 1 + 4 / (3 * ((q : ℚ) - 1)) := by
    have h1 : (q : ℚ) - 1 ≠ 0 := by linarith
    have h2 : (q : ℚ) ≠ 0 := by linarith
    have h3 : (1 : ℚ) - 1 / q = (q - 1) / q := by field_simp
    rw [h3]; field_simp; ring
  rw [← e]
  linarith

lemma sum_rf2_le (q n : ℕ) (hq : 2 ≤ q) :
    ∑ b ∈ Finset.range (n + 1), ∑ b' ∈ Finset.range (n + 1), rf (q ^ max b b') ≤
      1 + 4 * (3 * (q : ℚ) - 1) / (3 * ((q : ℚ) - 1) ^ 2) := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hx0 : 0 ≤ 1 / (q : ℚ) := by positivity
  have hx1 : 1 / (q : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hpt : ∀ b ∈ Finset.range (n + 1), ∑ b' ∈ Finset.range (n + 1), rf (q ^ max b b') =
      4 / 3 * ∑ b' ∈ Finset.range (n + 1), (1 / (q : ℚ)) ^ max b b' -
        1 / 3 * ∑ b' ∈ Finset.range (n + 1),
          (if b = 0 then (if b' = 0 then (1 : ℚ) else 0) else 0) := by
    intro b _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b' _
    rw [rf_pow q _ hq]
    congr 2
    rw [Nat.max_def]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h00 : ∑ b ∈ Finset.range (n + 1), ∑ b' ∈ Finset.range (n + 1),
      (if b = 0 then (if b' = 0 then (1 : ℚ) else 0) else 0) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; simp at h
  rw [h00]
  have hs := sq_le (1 / (q : ℚ)) hx0 hx1 (n + 1)
  have e : 4 / 3 * ((1 + 1 / (q : ℚ)) / (1 - 1 / (q : ℚ)) ^ 2) - 1 / 3 * 1 =
      1 + 4 * (3 * (q : ℚ) - 1) / (3 * ((q : ℚ) - 1) ^ 2) := by
    have h1 : (q : ℚ) - 1 ≠ 0 := by linarith
    have h2 : (q : ℚ) ≠ 0 := by linarith
    have h3 : (1 : ℚ) - 1 / q = (q - 1) / q := by field_simp
    rw [h3]; field_simp; ring
  rw [← e]
  linarith

end

end E7H1

/- Part 5: the moduli as stages, the Chinese remainder theorem, and the fold. -/

namespace E7H1

open Classical

noncomputable section

/-- Largest prime factor. -/
def topP (d : ℕ) : ℕ := d.primeFactors.sup id

def pre (r : ℕ → ℤ) (qs : List ℕ) (d : ℕ) : List (ℕ × ℤ) :=
  qs.map (fun q' => (q' ^ d.factorization q', r d))

/-- The stage of the prime `q`; `qs` are the smaller primes. -/
def stgS (D : Finset ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ) (q : ℕ) (qs : List ℕ) : Stage :=
  ⟨q ^ a q, fun x y => ∃ d ∈ D, topP d = q ∧ cyl (pre r qs d) x ∧
      ((q ^ d.factorization q : ℕ) : ℤ) ∣ (y : ℤ) - r d⟩

/-- One stage per prime of `Q = lcm D`, largest prime first. -/
def stg (D : Finset ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ) : List ℕ → List Stage
  | [] => []
  | q :: qs => stgS D r a q qs :: stg D r a qs

lemma compat_pre (D : Finset ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ) (d : ℕ) : ∀ qs : List ℕ,
    (∀ q ∈ qs, 0 < q) → (∀ q ∈ qs, d.factorization q ≤ a q) →
    compat (stg D r a qs) (pre r qs d)
  | [], _, _ => by simp [pre, stg, compat]
  | q :: qs, h0, h => by
    have hq := h0 q List.mem_cons_self
    exact ⟨pow_pos hq _, pow_dvd_pow q (h q List.mem_cons_self), pow_pos hq _,
      compat_pre D r a d qs (fun q' h' => h0 q' (List.mem_cons_of_mem _ h'))
        (fun q' h' => h q' (List.mem_cons_of_mem _ h'))⟩

lemma stg_pos (D : Finset ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ) : ∀ qs : List ℕ, (∀ q ∈ qs, 0 < q) →
    ∀ S ∈ stg D r a qs, 0 < S.N
  | [], _, S, hS => by simp [stg] at hS
  | q :: qs, h, S, hS => by
    simp only [stg, List.mem_cons] at hS
    rcases hS with rfl | hS
    · exact pow_pos (h q List.mem_cons_self) _
    · exact stg_pos D r a qs (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) S hS

lemma uncov (D : Finset ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ) : ∀ (qs x : List ℕ),
    box (stg D r a qs) x → ¬ covAny (stg D r a qs) x →
    ∀ d ∈ D, topP d ∈ qs → ¬ cyl (pre r qs d) x
  | [], _, _, _, d, _, h => by simp at h
  | _ :: _, [], hb, _, _, _, _ => by simp [stg, box] at hb
  | q :: qs, y :: x, hb, hc, d, hd, ht => by
    simp only [stg, stgS, covAny, not_or] at hc
    simp only [stg, box] at hb
    simp only [pre, List.map_cons, cyl]
    intro hcyl
    by_cases hq : topP d = q
    · exact hc.1 ⟨d, hd, hq, hcyl.2, hcyl.1⟩
    · have ht' : topP d ∈ qs := by
        rcases List.mem_cons.1 ht with h | h
        · exact absurd h hq
        · exact h
      exact uncov D r a qs x hb.2 hc.2 d hd ht' hcyl.2

/-- Coordinates match `z` modulo the full prime powers. -/
def mt (a : ℕ → ℕ) : List ℕ → List ℕ → ℕ → Prop
  | q :: qs, y :: x, z => ((q ^ a q : ℕ) : ℤ) ∣ (z : ℤ) - y ∧ mt a qs x z
  | _, _, _ => True

def MP (a : ℕ → ℕ) (qs : List ℕ) : ℕ := (qs.map (fun q => q ^ a q)).prod

lemma mt_shift (a : ℕ → ℕ) : ∀ (qs x : List ℕ) (z z' : ℕ), mt a qs x z' →
    ((MP a qs : ℕ) : ℤ) ∣ (z : ℤ) - z' → mt a qs x z
  | [], _, _, _, _, _ => by simp [mt]
  | _ :: _, [], _, _, _, _ => by simp [mt]
  | q :: qs, y :: x, z, z', h, hd => by
    simp only [mt] at h ⊢
    have hM : ((MP a (q :: qs) : ℕ) : ℤ) = ((q ^ a q : ℕ) : ℤ) * ((MP a qs : ℕ) : ℤ) := by
      simp [MP, List.map_cons, List.prod_cons]
    rw [hM] at hd
    refine ⟨?_, mt_shift a qs x z z' h.2 (dvd_trans (Dvd.intro_left _ rfl) hd)⟩
    have h1 : ((q ^ a q : ℕ) : ℤ) ∣ (z : ℤ) - z' := dvd_trans (Dvd.intro _ rfl) hd
    have := dvd_add h1 h.1
    rw [show (z : ℤ) - z' + (z' - y) = z - y by ring] at this
    exact this

lemma crt (D : Finset ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ) : ∀ (qs x : List ℕ),
    qs.Pairwise (· > ·) → (∀ q ∈ qs, q.Prime) → box (stg D r a qs) x → ∃ z : ℕ, mt a qs x z
  | [], _, _, _, _ => ⟨0, by simp [mt]⟩
  | _ :: _, [], _, _, hb => by simp [stg, box] at hb
  | q :: qs, y :: x, hs, hp, hb => by
    simp only [stg, box] at hb
    rw [List.pairwise_cons] at hs
    obtain ⟨z', hz'⟩ := crt D r a qs x hs.2 (fun q' h => hp q' (List.mem_cons_of_mem _ h)) hb.2
    have hq := hp q List.mem_cons_self
    have co : Nat.Coprime (q ^ a q) (MP a qs) := by
      unfold MP
      rw [Nat.coprime_list_prod_right_iff]
      intro n hn
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hn
      have hne : q ≠ q' := (hs.1 q' hq').ne'
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hq (hp q' (List.mem_cons_of_mem _ hq'))).2 hne)
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder co y z'
    refine ⟨k, ?_, mt_shift a qs x k z' hz' ?_⟩
    · exact Nat.modEq_iff_dvd.1 hk1.symm
    · exact Nat.modEq_iff_dvd.1 hk2.symm

lemma cyl_of_dvd (r : ℕ → ℤ) (a : ℕ → ℕ) (d : ℕ) : ∀ (qs x : List ℕ) (z : ℕ),
    x.length = qs.length → mt a qs x z → (∀ q ∈ qs, d.factorization q ≤ a q) →
    (d : ℤ) ∣ (z : ℤ) - r d → cyl (pre r qs d) x
  | [], [], _, _, _, _, _ => by simp [pre, cyl]
  | [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | q :: qs, y :: x, z, hl, hm, hle, hd => by
    simp only [mt] at hm
    simp only [pre, List.map_cons, cyl]
    refine ⟨?_, cyl_of_dvd r a d qs x z (by simpa using hl) hm.2
      (fun q' h => hle q' (List.mem_cons_of_mem _ h)) hd⟩
    have h1 : ((q ^ d.factorization q : ℕ) : ℤ) ∣ (d : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.ordProj_dvd d q)
    have h2 : ((q ^ d.factorization q : ℕ) : ℤ) ∣ ((q ^ a q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (pow_dvd_pow q (hle q List.mem_cons_self))
    have := dvd_sub (dvd_trans h1 hd) (dvd_trans h2 hm.1)
    rw [show (z : ℤ) - r d - (z - y) = y - r d by ring] at this
    exact this

lemma box_length (D : Finset ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ) : ∀ (qs x : List ℕ),
    box (stg D r a qs) x → x.length = qs.length
  | [], x, h => by simp [stg, box] at h; simp [h]
  | _ :: _, [], h => by simp [stg, box] at h
  | q :: qs, y :: x, h => by
    simp only [stg, box] at h
    simp [box_length D r a qs x h.2]

/- Weights of the moduli. -/

lemma rho_pre (r : ℕ → ℤ) (d : ℕ) : ∀ qs : List ℕ,
    rho (pre r qs d) = W1 qs (qs.map (fun q => d.factorization q))
  | [] => by simp [pre, rho, W1]
  | q :: qs => by simp only [pre, List.map_cons, rho, W1]; rw [← rho_pre r d qs]; rfl

lemma rho_mx (r : ℕ → ℤ) (d d' : ℕ) : ∀ qs : List ℕ, (∀ q ∈ qs, 2 ≤ q) →
    rho (mx (pre r qs d) (pre r qs d')) =
      W2 qs (qs.map (fun q => d.factorization q)) (qs.map (fun q => d'.factorization q))
  | [], _ => by simp [pre, mx, rho, W2]
  | q :: qs, hq => by
    have IH := rho_mx r d d' qs (fun q' h => hq q' (List.mem_cons_of_mem _ h))
    have h2 := hq q List.mem_cons_self
    simp only [List.map_cons, W2]
    rw [← IH]
    by_cases hd : q ^ d'.factorization q ∣ q ^ d.factorization q
    · have hle := (Nat.pow_dvd_pow_iff_le_right (by omega)).1 hd
      have e : mx (pre r (q :: qs) d) (pre r (q :: qs) d') =
          (q ^ d.factorization q, r d) :: mx (pre r qs d) (pre r qs d') := by
        simp [pre, mx, hd]
      rw [e, max_eq_left hle]; rfl
    · have hlt : ¬ d'.factorization q ≤ d.factorization q := fun h =>
        hd ((Nat.pow_dvd_pow_iff_le_right (by omega)).2 h)
      have e : mx (pre r (q :: qs) d) (pre r (q :: qs) d') =
          (q ^ d'.factorization q, r d') :: mx (pre r qs d) (pre r qs d') := by
        simp [pre, mx, hd]
      rw [e, max_eq_right (by omega)]; rfl

lemma mem_boxE (a : ℕ → ℕ) (f : ℕ → ℕ) : ∀ qs : List ℕ, (∀ q ∈ qs, f q ≤ a q) →
    qs.map f ∈ boxE a qs
  | [], _ => by simp [boxE]
  | q :: qs, h => by
    simp only [boxE, List.map_cons, Finset.mem_image]
    refine ⟨(f q, qs.map f), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_range]
    exact ⟨by have := h q List.mem_cons_self; omega,
      mem_boxE a f qs (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))⟩

/-- `∑_{b ≤ n, b ≥ 1} q^{-b} ≤ 1/(q-1)`. -/
lemma geo_top (q n : ℕ) (hq : 2 ≤ q) :
    ∑ b ∈ Finset.range (n + 1), (if b = 0 then (0 : ℚ) else (1 / (q : ℚ)) ^ b) ≤
      1 / ((q : ℚ) - 1) := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hx0 : 0 ≤ 1 / (q : ℚ) := by positivity
  have hx1 : 1 / (q : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hpt : ∀ b ∈ Finset.range (n + 1), (if b = 0 then (0 : ℚ) else (1 / (q : ℚ)) ^ b) =
      (1 / (q : ℚ)) ^ b - (if b = 0 then 1 else 0) := by
    intro b _; split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (n + 1)) 0]
  simp only [Finset.mem_range, Nat.succ_pos, if_true]
  have hg := geom_le (1 / (q : ℚ)) hx0 hx1 (n + 1)
  have e : 1 / (1 - 1 / (q : ℚ)) - 1 = 1 / ((q : ℚ) - 1) := by
    have h1 : (q : ℚ) - 1 ≠ 0 := by linarith
    have h2 : (q : ℚ) ≠ 0 := by linarith
    have h3 : (1 : ℚ) - 1 / q = (q - 1) / q := by field_simp
    rw [h3]; field_simp; ring
  linarith

lemma geo_top_nonneg (q b : ℕ) : 0 ≤ (if b = 0 then (0 : ℚ) else (1 / (q : ℚ)) ^ b) := by
  split_ifs <;> positivity

lemma listprod_le (l : List ℕ) (f g : ℕ → ℚ) (h0 : ∀ q ∈ l, 0 ≤ f q)
    (h : ∀ q ∈ l, f q ≤ g q) : (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.prod_cons]
    have hf := h0 q List.mem_cons_self
    have hl0 : 0 ≤ (l.map f).prod := List.prod_nonneg (by
      intro x hx; obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hx
      exact h0 q' (List.mem_cons_of_mem _ hq'))
    exact mul_le_mul (h q List.mem_cons_self)
      (ih (fun q' h' => h0 q' (List.mem_cons_of_mem _ h')) (fun q' h' => h q' (List.mem_cons_of_mem _ h')))
      hl0 (hf.trans (h q List.mem_cons_self))

/-- The fold of the statement. -/
def F3 (s : ℚ × ℚ × ℚ) (p : ℕ) : ℚ × ℚ × ℚ :=
  (s.1 * (1 + 4 / (3 * ((p : ℚ) - 1))),
   s.2.1 * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)),
   s.2.2 + min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2)))

def G3 (qs : List ℕ) : ℚ × ℚ × ℚ := qs.reverse.foldl F3 (1, 1, 0)

lemma G3_cons (q : ℕ) (qs : List ℕ) : G3 (q :: qs) = F3 (G3 qs) q := by
  simp [G3, List.reverse_cons, List.foldl_append]

lemma G3_fst : ∀ qs : List ℕ, (G3 qs).1 = (qs.map (fun q : ℕ => 1 + 4 / (3 * ((q : ℚ) - 1)))).prod
  | [] => by simp [G3]
  | q :: qs => by rw [G3_cons]; simp only [F3, List.map_cons, List.prod_cons]; rw [G3_fst qs]; ring

lemma G3_snd : ∀ qs : List ℕ, (G3 qs).2.1 =
    (qs.map (fun q : ℕ => 1 + 4 * (3 * (q : ℚ) - 1) / (3 * ((q : ℚ) - 1) ^ 2))).prod
  | [] => by simp [G3]
  | q :: qs => by rw [G3_cons]; simp only [F3, List.map_cons, List.prod_cons]; rw [G3_snd qs]; ring

/-- Main budget bound, by induction over the suffixes of the prime list. -/
theorem budget_le (D : Finset ℕ) (r : ℕ → ℤ) (Q : ℕ) (hQ : Q ≠ 0)
    (hD : ∀ d ∈ D, 1 < d ∧ d ∣ Q) : ∀ qs : List ℕ,
    qs.Pairwise (· > ·) → (∀ q ∈ qs, q ∈ Q.primeFactors) →
    (∀ p ∈ Q.primeFactors, ∀ q ∈ qs, p ≤ q → p ∈ qs) →
    budget (stg D r (fun q => Q.factorization q) qs) ≤ (G3 qs).2.2
  | [], _, _, _ => by simp [stg, budget, G3]
  | q :: qs, hs, hm, hinv => by
    set a : ℕ → ℕ := fun q => Q.factorization q with ha
    rw [List.pairwise_cons] at hs
    have hmq : ∀ q' ∈ qs, q' ∈ Q.primeFactors := fun q' h => hm q' (List.mem_cons_of_mem _ h)
    have hinv' : ∀ p ∈ Q.primeFactors, ∀ q' ∈ qs, p ≤ q' → p ∈ qs := by
      intro p hp q' hq' hle
      rcases List.mem_cons.1 (hinv p hp q' (List.mem_cons_of_mem _ hq') hle) with h | h
      · have := hs.1 q' hq'; omega
      · exact h
    have IH := budget_le D r Q hQ hD qs hs.2 hmq hinv'
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (hm q List.mem_cons_self)
    have hq2 : 2 ≤ q := hqp.two_le
    have hq2' : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => (Nat.prime_of_mem_primeFactors (hmq q' h)).two_le
    have hdne : ∀ d ∈ D, d ≠ 0 := fun d hd => by have := (hD d hd).1; omega
    have hfac : ∀ d ∈ D, ∀ p, d.factorization p ≤ a p := fun d hd p =>
      ((Nat.factorization_le_iff_dvd (hdne d hd) hQ).2 (hD d hd).2) p
    -- the moduli of this stage
    set T := D.filter (fun d => topP d = q) with hT
    have hTpf : ∀ d ∈ T, ∀ p ∈ d.primeFactors, p ∈ q :: qs := by
      intro d hd p hp
      rw [Finset.mem_filter] at hd
      have hpQ : p ∈ Q.primeFactors := Nat.primeFactors_mono (hD d hd.1).2 hQ hp
      have hle : p ≤ topP d := Finset.le_sup (f := id) hp
      rw [hd.2] at hle
      exact hinv p hpQ q List.mem_cons_self hle
    have hqd : ∀ d ∈ T, 1 ≤ d.factorization q := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (hD d hd.1).1
      obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne id
      have : topP d = p := hpe
      rw [hd.2] at this
      subst this
      have : q ∈ d.factorization.support := by rw [Nat.support_factorization]; exact hp
      exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 this)
    have hinj : ∀ d ∈ T, ∀ d' ∈ T, (d.factorization q, qs.map (fun p => d.factorization p)) =
        (d'.factorization q, qs.map (fun p => d'.factorization p)) → d = d' := by
      intro d hd d' hd' h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have hd0 := hdne d (Finset.mem_filter.1 hd).1
      have hd0' := hdne d' (Finset.mem_filter.1 hd').1
      apply Nat.eq_of_factorization_eq hd0 hd0'
      intro p
      by_cases hp : p ∈ q :: qs
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact h1
        · exact (List.map_inj_left.1 h2) p hp
      · have z1 : d.factorization p = 0 := by
          by_contra hne
          have : p ∈ d.primeFactors := by
            rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 hne
          exact hp (hTpf d hd p this)
        have z2 : d'.factorization p = 0 := by
          by_contra hne
          have : p ∈ d'.primeFactors := by
            rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 hne
          exact hp (hTpf d' hd' p this)
        rw [z1, z2]
    have hU : ∀ d ∈ T, (d.factorization q, qs.map (fun p => d.factorization p)) ∈
        Finset.range (a q + 1) ×ˢ boxE a qs := by
      intro d hd
      have hdD := (Finset.mem_filter.1 hd).1
      rw [Finset.mem_product, Finset.mem_range]
      exact ⟨by have := hfac d hdD q; omega,
        mem_boxE a _ qs (fun p _ => hfac d hdD p)⟩
    have hqpos : 0 < q := hqp.pos
    -- the stage-level moment bound
    have hcm := E_cm_le (stgS D r a q qs) (pow_pos hqpos _) (stg D r a qs) T
      (fun d => pre r qs d) (fun d => q ^ d.factorization q) (fun d => r d)
      (by
        intro x y hc
        obtain ⟨d, hd, ht, hcyl, hdv⟩ := hc
        exact ⟨d, Finset.mem_filter.2 ⟨hd, ht⟩, hcyl, hdv⟩)
      (by
        intro d hd
        exact ⟨pow_pos hqpos _, pow_dvd_pow q (hfac d (Finset.mem_filter.1 hd).1 q)⟩)
      (by
        intro d hd
        exact compat_pre D r a d qs (fun q' h => by have := hq2' q' h; omega)
          (fun q' _ => hfac d (Finset.mem_filter.1 hd).1 q'))
    have hq1 : (1 : ℚ) ≤ (q : ℚ) - 1 := by
      have : (2 : ℚ) ≤ q := by exact_mod_cast hq2
      linarith
    set φ : ℕ → ℕ × List ℕ := fun d => (d.factorization q, qs.map (fun p => d.factorization p))
      with hφ
    set U := Finset.range (a q + 1) ×ˢ boxE a qs with hUdef
    let tp : ℕ → ℚ := fun b => if b = 0 then (0 : ℚ) else (1 / (q : ℚ)) ^ b
    have tp_nn : ∀ b, 0 ≤ tp b := fun b => geo_top_nonneg q b
    have tp_eq : ∀ d ∈ T, tp (d.factorization q) = 1 / (((q ^ d.factorization q : ℕ) : ℚ)) := by
      intro d hd
      have := hqd d hd
      simp only [tp, if_neg (show d.factorization q ≠ 0 by omega)]
      push_cast
      rw [one_div_pow]
    have hsumT := geo_top q (a q) hq2
    have hP1 : (∑ e ∈ boxE a qs, W1 qs e) ≤ (G3 qs).1 := by
      rw [sum_W1, G3_fst]
      apply listprod_le
      · intro q' _; exact Finset.sum_nonneg (fun b _ => rf_nonneg _)
      · intro q' h; exact sum_rf_le q' (a q') (hq2' q' h)
    have hP2 : (∑ e ∈ boxE a qs, ∑ e' ∈ boxE a qs, W2 qs e e') ≤ (G3 qs).2.1 := by
      rw [sum_W2, G3_snd]
      apply listprod_le
      · intro q' _
        exact Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun b' _ => rf_nonneg _))
      · intro q' h; exact sum_rf2_le q' (a q') (hq2' q' h)
    have hW1nn : 0 ≤ ∑ e ∈ boxE a qs, W1 qs e := Finset.sum_nonneg (fun e _ => W1_nonneg qs e)
    have hW2nn : 0 ≤ ∑ e ∈ boxE a qs, ∑ e' ∈ boxE a qs, W2 qs e e' :=
      Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun e' _ => W2_nonneg qs e e'))
    have htpnn : 0 ≤ ∑ b ∈ Finset.range (a q + 1), tp b :=
      Finset.sum_nonneg (fun b _ => tp_nn b)
    -- first moment
    have hS1 : ∑ d ∈ T, rho (pre r qs d) / (((q ^ d.factorization q : ℕ) : ℚ)) ≤
        (G3 qs).1 / ((q : ℚ) - 1) := by
      have e1 : ∀ d ∈ T, rho (pre r qs d) / (((q ^ d.factorization q : ℕ) : ℚ)) =
          (fun u : ℕ × List ℕ => tp u.1 * W1 qs u.2) (φ d) := by
        intro d hd
        simp only [hφ]
        rw [tp_eq d hd, rho_pre]
        ring
      rw [Finset.sum_congr rfl e1]
      refine (sum_le_of_inj T U φ hinj hU _
        (fun u _ => mul_nonneg (tp_nn _) (W1_nonneg _ _))).trans ?_
      rw [hUdef, sum_prod_mul (f := tp) (g := fun e => W1 qs e)]
      calc (∑ b ∈ Finset.range (a q + 1), tp b) * (∑ e ∈ boxE a qs, W1 qs e)
          ≤ (1 / ((q : ℚ) - 1)) * (G3 qs).1 := mul_le_mul hsumT hP1 hW1nn (by positivity)
        _ = (G3 qs).1 / ((q : ℚ) - 1) := by ring
    -- second moment
    have hS2 : 4 / 3 * ∑ d ∈ T, ∑ d' ∈ T, rho (mx (pre r qs d) (pre r qs d')) /
        ((((q ^ d.factorization q : ℕ) : ℚ)) * (((q ^ d'.factorization q : ℕ) : ℚ))) ≤
        4 * (G3 qs).2.1 / (3 * ((q : ℚ) - 1) ^ 2) := by
      let G2f : ℕ × List ℕ → ℕ × List ℕ → ℚ := fun u u' =>
        (tp u.1 * tp u'.1) * W2 qs u.2 u'.2
      have G2nn : ∀ u u', 0 ≤ G2f u u' := fun u u' =>
        mul_nonneg (mul_nonneg (tp_nn _) (tp_nn _)) (W2_nonneg _ _ _)
      have e2 : ∀ d ∈ T, ∀ d' ∈ T, rho (mx (pre r qs d) (pre r qs d')) /
          ((((q ^ d.factorization q : ℕ) : ℚ)) * (((q ^ d'.factorization q : ℕ) : ℚ))) =
          G2f (φ d) (φ d') := by
        intro d hd d' hd'
        simp only [G2f, hφ]
        rw [tp_eq d hd, tp_eq d' hd', rho_mx r d d' qs hq2']
        ring
      have step : ∑ d ∈ T, ∑ d' ∈ T, rho (mx (pre r qs d) (pre r qs d')) /
          ((((q ^ d.factorization q : ℕ) : ℚ)) * (((q ^ d'.factorization q : ℕ) : ℚ))) ≤
          ∑ u ∈ U, ∑ u' ∈ U, G2f u u' := by
        calc _ = ∑ d ∈ T, ∑ d' ∈ T, G2f (φ d) (φ d') := by
              apply Finset.sum_congr rfl; intro d hd
              apply Finset.sum_congr rfl; intro d' hd'
              exact e2 d hd d' hd'
          _ ≤ ∑ d ∈ T, ∑ u' ∈ U, G2f (φ d) u' := by
              apply Finset.sum_le_sum; intro d _
              exact sum_le_of_inj T U φ hinj hU (G2f (φ d)) (fun u' _ => G2nn _ _)
          _ ≤ ∑ u ∈ U, ∑ u' ∈ U, G2f u u' :=
              sum_le_of_inj T U φ hinj hU (fun u => ∑ u' ∈ U, G2f u u')
                (fun u _ => Finset.sum_nonneg (fun u' _ => G2nn _ _))
      have hfac4 : ∑ u ∈ U, ∑ u' ∈ U, G2f u u' =
          (∑ b ∈ Finset.range (a q + 1), tp b) ^ 2 *
            (∑ e ∈ boxE a qs, ∑ e' ∈ boxE a qs, W2 qs e e') := by
        rw [hUdef, sum4 (f := fun b b' => tp b * tp b') (g := fun e e' => W2 qs e e')]
        congr 1
        rw [sq, Finset.sum_mul_sum]
      have hsq : (∑ b ∈ Finset.range (a q + 1), tp b) ^ 2 ≤ (1 / ((q : ℚ) - 1)) ^ 2 :=
        pow_le_pow_left₀ htpnn hsumT 2
      calc 4 / 3 * _ ≤ 4 / 3 * ((1 / ((q : ℚ) - 1)) ^ 2 * (G3 qs).2.1) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            refine step.trans ?_
            rw [hfac4]
            exact mul_le_mul hsq hP2 hW2nn (by positivity)
        _ = 4 * (G3 qs).2.1 / (3 * ((q : ℚ) - 1) ^ 2) := by
            have : (q : ℚ) - 1 ≠ 0 := by linarith
            field_simp
    have hstage : E (stg D r a qs) (cm (stgS D r a q qs)) ≤
        min ((G3 qs).1 / ((q : ℚ) - 1)) (4 * (G3 qs).2.1 / (3 * ((q : ℚ) - 1) ^ 2)) :=
      hcm.trans (min_le_min hS1 hS2)
    show budget (stg D r a qs) + E (stg D r a qs) (cm (stgS D r a q qs)) ≤ (G3 (q :: qs)).2.2
    rw [G3_cons]
    simp only [F3]
    linarith

/-- BBMST Theorems 3.1 + 3.2 with `δ = 1/4`. -/
theorem H1_proof : ∀ (D : Finset ℕ) (r : ℕ → ℤ),
  (∀ d ∈ D, 1 < d ∧ Odd d ∧ ¬ 3 ∣ d) →
  (((D.lcm id).primeFactors.sort (· ≤ ·)).foldl
      (fun (s : ℚ × ℚ × ℚ) (p : ℕ) =>
        (s.1 * (1 + 4 / (3 * ((p : ℚ) - 1))),
         s.2.1 * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)),
         s.2.2 + min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2))))
      (1, 1, 0)).2.2 < 1 →
  ∃ z : ℤ, ∀ d ∈ D, ¬ (d : ℤ) ∣ z - r d := by
  intro D r hD hη
  set Q := D.lcm id with hQdef
  have hdQ : ∀ d ∈ D, d ∣ Q := fun d hd => Finset.dvd_lcm (f := id) hd
  have hdne : ∀ d ∈ D, d ≠ 0 := fun d hd => by have := (hD d hd).1; omega
  have hQ : Q ≠ 0 := by
    intro h0
    have h1 : Q ∣ ∏ d ∈ D, d :=
      Finset.lcm_dvd (fun d hd => Finset.dvd_prod_of_mem (fun x => x) hd)
    rw [h0, zero_dvd_iff, Finset.prod_eq_zero_iff] at h1
    obtain ⟨d, hd, h⟩ := h1
    exact hdne d hd h
  set ps := Q.primeFactors.sort (· ≤ ·) with hps
  set qs := ps.reverse with hqs
  have hs : qs.Pairwise (· > ·) := List.pairwise_reverse.2 (Finset.sortedLT_sort _).pairwise
  have hm : ∀ q ∈ qs, q ∈ Q.primeFactors := fun q h => by
    rw [hqs, List.mem_reverse, hps, Finset.mem_sort] at h; exact h
  have hm' : ∀ p ∈ Q.primeFactors, p ∈ qs := fun p h => by
    rw [hqs, List.mem_reverse, hps, Finset.mem_sort]; exact h
  set a : ℕ → ℕ := fun q => Q.factorization q with ha
  have hb := budget_le D r Q hQ (fun d hd => ⟨(hD d hd).1, hdQ d hd⟩) qs hs hm
    (fun p hp _ _ _ => hm' p hp)
  have hG : G3 qs = ps.foldl F3 (1, 1, 0) := by simp [G3, hqs]
  have hlt : budget (stg D r a qs) < 1 := by
    refine lt_of_le_of_lt hb ?_
    rw [hG]; exact hη
  have hpos : ∀ q ∈ qs, 0 < q := fun q h => (Nat.prime_of_mem_primeFactors (hm q h)).pos
  obtain ⟨x, hbox, hnc⟩ := exists_uncovered (stg D r a qs) (stg_pos D r a qs hpos) hlt
  obtain ⟨z, hz⟩ := crt D r a qs x hs (fun q h => Nat.prime_of_mem_primeFactors (hm q h)) hbox
  refine ⟨z, fun d hd hdv => ?_⟩
  have htop : topP d ∈ qs := by
    have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (hD d hd).1
    obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne id
    have : topP d = p := hpe
    rw [this]
    exact hm' p (Nat.primeFactors_mono (hdQ d hd) hQ hp)
  have hfac : ∀ q ∈ qs, d.factorization q ≤ a q := fun q _ =>
    ((Nat.factorization_le_iff_dvd (hdne d hd) hQ).2 (hdQ d hd)) q
  exact uncov D r a qs x hbox hnc d hd htop
    (cyl_of_dvd r a d qs x z (box_length D r a qs x hbox) hz hfac hdv)

end

end E7H1

namespace E7Budget

/-- The two moment multipliers and the accumulated distortion cost. -/
abbrev State := ℚ × ℚ × ℚ

private abbrev step := E7H1.F3

private lemma step_mono {s t : State} (hst : s ≤ t) {p : ℕ} (hp : 5 ≤ p) :
    step s p ≤ step t p := by
  have h : (0 : ℚ) < (p : ℚ) - 1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  have h' : (0 : ℚ) ≤ 3 * (p : ℚ) - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right hst.1 (by positivity)
  · exact mul_le_mul_of_nonneg_right hst.2.1 (by positivity)
  · exact add_le_add hst.2.2 (min_le_min
      (div_le_div_of_nonneg_right hst.1 h.le)
      (div_le_div_of_nonneg_right (by gcongr; exact hst.2.1) (by positivity)))

private lemma le_step {s : State} (hs : (0, 0, 0) ≤ s) {p : ℕ} (hp : 5 ≤ p) :
    s ≤ step s p := by
  have h : (0 : ℚ) < (p : ℚ) - 1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  have h' : (0 : ℚ) ≤ 3 * (p : ℚ) - 1 := by linarith
  have hA : 0 ≤ s.1 := hs.1
  have hB : 0 ≤ s.2.1 := hs.2.1
  refine ⟨?_, ?_, ?_⟩
  · exact le_mul_of_one_le_right hA (le_add_of_nonneg_right (by positivity))
  · exact le_mul_of_one_le_right hB (le_add_of_nonneg_right (by positivity))
  · exact le_add_of_nonneg_right (le_min (by positivity) (by positivity))

private lemma fold_nonneg (ps : List ℕ) (hps : ∀ p ∈ ps, 5 ≤ p) (s : State)
    (hs : (0, 0, 0) ≤ s) : (0, 0, 0) ≤ ps.foldl step s := by
  induction ps generalizing s with
  | nil => exact hs
  | cons p ps ih =>
    exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _
      (hs.trans (le_step hs (hps p List.mem_cons_self)))

private lemma fold_sublist {ps qs : List ℕ} (hsub : ps.Sublist qs)
    (hqs : ∀ p ∈ qs, 5 ≤ p) {s t : State} (hs : (0, 0, 0) ≤ s) (hst : s ≤ t) :
    ps.foldl step s ≤ qs.foldl step t := by
  induction hsub generalizing s t with
  | slnil => exact hst
  | @cons ps qs p hsub ih =>
    exact ih (fun q hq => hqs q (List.mem_cons_of_mem _ hq)) hs
      (hst.trans (le_step (hs.trans hst) (hqs p List.mem_cons_self)))
  | @cons_cons ps qs p hsub ih =>
    have hp := hqs p List.mem_cons_self
    exact ih (fun q hq => hqs q (List.mem_cons_of_mem _ hq))
      (hs.trans (le_step hs hp)) (step_mono hst hp)

/-- The ceiling of a nonnegative quotient, computed in natural arithmetic. -/
private def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

private lemma le_ceilDiv (a b : ℕ) (hb : 0 < b) :
    (a : ℚ) / b ≤ (ceilDiv a b : ℕ) := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbq]
  exact_mod_cast (show a ≤ ceilDiv a b * b by
    have h := Nat.mod_add_div (a + b - 1) b
    have hm := Nat.mod_lt (a + b - 1) hb
    unfold ceilDiv
    rw [Nat.mul_comm]
    omega)

private abbrev Units := ℕ × ℕ × ℕ
private def scale : ℕ := 10^9
private def unscale (u : Units) : State :=
  ((u.1 : ℚ) / scale, (u.2.1 : ℚ) / scale, (u.2.2 : ℚ) / scale)

private def roundStep (u : Units) (p : ℕ) : Units :=
  let t := p - 1
  (u.1 + ceilDiv (4 * u.1) (3 * t),
   u.2.1 + ceilDiv (4 * u.2.1 * (3 * p - 1)) (3 * t ^ 2),
   u.2.2 + min (ceilDiv u.1 t) (ceilDiv (4 * u.2.1) (3 * t ^ 2)))

private lemma step_le_roundStep (u : Units) {p : ℕ} (hp : 5 ≤ p) :
    step (unscale u) p ≤ unscale (roundStep u p) := by
  have ht : 0 < p - 1 := by omega
  have hp1 : 1 ≤ p := by omega
  have hpn : (p : ℚ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))).ne'
  have hp3 : 1 ≤ 3 * p := by omega
  have hd : 0 < 3 * (p - 1) := by omega
  have hd' : 0 < 3 * (p - 1)^2 := by positivity
  have hs : (0 : ℚ) < scale := by norm_num [scale]
  have hA := le_ceilDiv (4 * u.1) _ hd
  have hB := le_ceilDiv (4 * u.2.1 * (3 * p - 1)) _ hd'
  have hC := le_ceilDiv u.1 _ ht
  have hD := le_ceilDiv (4 * u.2.1) _ hd'
  push_cast [Nat.cast_sub hp1, Nat.cast_sub hp3] at hA hB hC hD
  simp only [step, E7H1.F3, roundStep, unscale, Nat.cast_add, Nat.cast_min]
  refine ⟨?_, ?_, ?_⟩
  · apply (le_div_iff₀ hs).mpr
    calc (↑u.1 / ↑scale * (1 + 4 / (3 * (↑p - 1)))) * ↑scale
        = (u.1 : ℚ) + (4 * u.1) / (3 * (↑p - 1)) := by field_simp [hs.ne', hpn]
      _ ≤ _ := add_le_add_right hA _
  · apply (le_div_iff₀ hs).mpr
    calc (↑u.2.1 / ↑scale * (1 + 4 * (3 * ↑p - 1) / (3 * (↑p - 1)^2))) * ↑scale
        = (u.2.1 : ℚ) + (4 * u.2.1 * (3 * ↑p - 1)) / (3 * (↑p - 1)^2) := by
          field_simp [hs.ne', hpn]
      _ ≤ _ := add_le_add_right hB _
  · dsimp only
    have hC' : (u.1 : ℚ) / scale / ((p : ℚ) - 1) ≤
        (ceilDiv u.1 (p - 1) : ℚ) / scale := by
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right hC hs.le
    have hD' : 4 * ((u.2.1 : ℚ) / scale) / (3 * ((p : ℚ) - 1)^2) ≤
        (ceilDiv (4 * u.2.1) (3 * (p - 1)^2) : ℚ) / scale := by
      calc _ = (4 * (u.2.1 : ℚ) / (3 * ((p : ℚ) - 1)^2)) / scale := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hD hs.le
    rw [add_div, ← min_div_div_right hs.le]
    exact add_le_add_right (min_le_min hC' hD') _

private lemma fold_le_rounded (ps : List ℕ) (hps : ∀ p ∈ ps, 5 ≤ p) (s : State) (u : Units)
    (h : s ≤ unscale u) : ps.foldl step s ≤ unscale (ps.foldl roundStep u) := by
  induction ps generalizing s u with
  | nil => exact h
  | cons p ps ih =>
    have hp := hps p List.mem_cons_self
    exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _ _
      ((step_mono h hp).trans (step_le_roundStep u hp))

/-- Trial divisors for the finite computation. A prime always passes the test. -/
private def trialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167]

private def candidate (p : ℕ) : Bool :=
  (5 ≤ p) && trialDivisors.all (fun d => p ≤ d || p % d != 0)

private lemma prime_candidate {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : candidate p = true := by
  simp only [candidate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h5, fun d hd => ?_⟩
  by_cases h : p ≤ d
  · simp [h]
  · have hd1 : d ≠ 1 := by
      intro he
      subst d
      revert hd
      decide
    have hn : ¬d ∣ p := by
      intro hdp
      rcases (Nat.dvd_prime hp).mp hdp with he | he
      · exact hd1 he
      · omega
    simp [h, Nat.dvd_iff_mod_eq_zero] at hn ⊢
    exact hn

private def candidates (start length : ℕ) : List ℕ :=
  (List.range' start length).filter candidate

private lemma candidates_lower {a n p : ℕ} (hp : p ∈ candidates a n) : 5 ≤ p := by
  have h := (List.mem_filter.mp hp).2
  simp only [candidate, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private lemma candidates_append (a m n : ℕ) :
    candidates a (m + n) = candidates a m ++ candidates (a + m) n := by
  simp only [candidates, ← List.filter_append, List.range'_append_1]

private def roundedBlocks : ℕ → Units
  | 0 => (scale, scale, 0)
  | n + 1 => (candidates (2310 * n) 2310).foldl roundStep (roundedBlocks n)

private lemma roundedBlocks_eq (n : ℕ) :
    roundedBlocks n = (candidates 0 (2310 * n)).foldl roundStep (scale, scale, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [roundedBlocks, ih, Nat.mul_succ, candidates_append, List.foldl_append, zero_add]

/- The exact integer states at the ends of the twelve intervals. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma roundedBlock0 :
    (candidates 0 2310).foldl roundStep (1000000000, 1000000000, 0) =
      (7506545854, 341267434054, 783849018) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma roundedBlock1 :
    (candidates 2310 2310).foldl roundStep (7506545854, 341267434054, 783849018) =
      (8402822105, 478651175630, 797967050) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma roundedBlock2 :
    (candidates 4620 2310).foldl roundStep (8402822105, 478651175630, 797967050) =
      (8945801799, 577552837966, 803808793) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma roundedBlock3 :
    (candidates 6930 2310).foldl roundStep (8945801799, 577552837966, 803808793) =
      (9332456794, 655718214872, 807064314) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma roundedBlock4 :
    (candidates 9240 2310).foldl roundStep (9332456794, 655718214872, 807064314) =
      (9633642658, 721270523356, 809185513) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma roundedBlock5 :
    (candidates 11550 2310).foldl roundStep (9633642658, 721270523356, 809185513) =
      (9886263891, 779509453662, 810719969) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma roundedBlock6 :
    (candidates 13860 2310).foldl roundStep (9886263891, 779509453662, 810719969) =
      (10101225173, 831468275547, 811875943) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma roundedBlock7 :
    (candidates 16170 2310).foldl roundStep (10101225173, 831468275547, 811875943) =
      (10287113851, 878219822884, 812776148) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma roundedBlock8 :
    (candidates 18480 2310).foldl roundStep (10287113851, 878219822884, 812776148) =
      (10446059489, 919558554592, 813477870) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma roundedBlock9 :
    (candidates 20790 2310).foldl roundStep (10446059489, 919558554592, 813477870) =
      (10598214635, 960327685011, 814097607) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma roundedBlock10 :
    (candidates 23100 2310).foldl roundStep (10598214635, 960327685011, 814097607) =
      (10727892077, 996010816336, 814588837) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma roundedBlock11 :
    (candidates 25410 2310).foldl roundStep (10727892077, 996010816336, 814588837) =
      (10847784413, 1029778040490, 815013620) := by decide +kernel

private lemma roundedPrefix : roundedBlocks 12 = (10847784413, 1029778040490, 815013620) := by
  simp only [roundedBlocks, Nat.reduceMul, scale, Nat.reducePow,
    roundedBlock0, roundedBlock1, roundedBlock2, roundedBlock3, roundedBlock4, roundedBlock5,
    roundedBlock6, roundedBlock7, roundedBlock8, roundedBlock9, roundedBlock10, roundedBlock11]

private lemma head_bound {ps : List ℕ} (hps : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p ∧ p < 27720) :
    (ps.foldl step (1, 1, 0)).2.1 ≤ 1030 ∧
    (ps.foldl step (1, 1, 0)).2.2 ≤ 102 / 125 := by
  have hsub : ps.Sublist (candidates 0 27720) := by
    apply List.sublist_of_subperm_of_pairwise (r := (· < ·)) _ hps
      ((List.pairwise_lt_range' (s := 0) (n := 27720)).filter candidate)
    apply List.subperm_of_subset hps.nodup
    intro p hm
    obtain ⟨hprime, h5, hlt⟩ := hp p hm
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨Nat.zero_le _, hlt⟩,
      prime_candidate hprime h5⟩
  have hs : (0, 0, 0) ≤ ((1, 1, 0) : State) := by decide
  have hs' : ((1, 1, 0) : State) ≤ unscale (scale, scale, 0) := by decide +kernel
  have hfull := fold_le_rounded (candidates 0 27720) (fun _ => candidates_lower) _ _ hs'
  have he : roundedBlocks 12 = (candidates 0 27720).foldl roundStep (scale, scale, 0) :=
    roundedBlocks_eq 12
  rw [← he, roundedPrefix] at hfull
  have h := (fold_sublist hsub (fun _ => candidates_lower) hs le_rfl).trans hfull
  refine ⟨h.2.1.trans ?_, h.2.2.trans ?_⟩ <;> norm_num [unscale, scale]

/-- Each interval of length 2310 starting at a multiple of 2310 contains at most
480 primes greater than 2310, by reduction to the reduced residue classes. -/
private lemma block_length (k : ℕ) (hk : 12 ≤ k) (ps : List ℕ)
    (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, p.Prime ∧ 2310 * k ≤ p ∧ p < 2310 * (k + 1)) :
    ps.length ≤ 480 := by
  have hφ : (2310 : ℕ).totient = 480 := by
    change (2 * (3 * (5 * (7 * 11)))).totient = 480
    rw [Nat.totient_mul (show Nat.Coprime 2 (3 * (5 * (7 * 11))) by decide),
      Nat.totient_mul (show Nat.Coprime 3 (5 * (7 * 11)) by decide),
      Nat.totient_mul (show Nat.Coprime 5 (7 * 11) by decide),
      Nat.totient_mul (show Nat.Coprime 7 11 by decide),
      Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three,
      Nat.totient_prime Nat.prime_five, Nat.totient_prime Nat.prime_seven,
      Nat.totient_prime Nat.prime_eleven]
  rw [← hφ, Nat.totient_eq_card_coprime, ← List.toFinset_card_of_nodup hs.nodup]
  apply Finset.card_le_card_of_injOn (fun p => p - 2310 * k)
  · intro p hm
    have ⟨hprime, hlo, hhi⟩ := hp p (List.mem_toFinset.mp hm)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (show p - 2310 * k < 2310 by omega), ?_⟩
    have hc : Nat.Coprime 2310 p := by
      apply Nat.Coprime.symm
      apply hprime.coprime_iff_not_dvd.mpr
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2310) hd
      omega
    apply (Nat.coprime_add_mul_left_right 2310 _ k).mp
    rwa [Nat.sub_add_cancel hlo]
  · intro a ha b hb he
    have ha' := (hp a (List.mem_toFinset.mp ha)).2.1
    have hb' := (hp b (List.mem_toFinset.mp hb)).2.1
    dsimp at he
    omega

private def reciprocal (k : ℕ) : ℚ := 1 / (k : ℚ)

private lemma reciprocal_bounds {k : ℕ} (hk : 12 ≤ k) :
    0 < reciprocal k ∧ reciprocal k ≤ 1 / 12 := by
  have hq : (12 : ℚ) ≤ k := by exact_mod_cast hk
  refine ⟨div_pos (by norm_num) (by linarith), ?_⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq

private def blockGrowth (k : ℕ) : ℚ := reciprocal k / 576
private def blockCost (k : ℕ) : ℚ := (4 / (3 * 2310 ^ 2)) * reciprocal k ^ 2

/-- Bounds for the contribution of one prime within a block. -/
private lemma step_block {k p : ℕ} (hk : 12 ≤ k) (hp : 2310 * k < p)
    {s : State} (hs : (0, 0, 0) ≤ s) :
    (step s p).2.1 ≤ s.2.1 * (1 + blockGrowth k) ∧
      (step s p).2.2 ≤ s.2.2 + blockCost k * s.2.1 := by
  have hB : 0 ≤ s.2.1 := hs.2.1
  have hq : (12 : ℚ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℚ) < k := by linarith
  have hlow : 2310 * (k : ℚ) ≤ (p : ℚ) - 1 := by
    have h : (2310 * k + 1 : ℕ) ≤ p := by omega
    exact le_sub_iff_add_le.mpr (by exact_mod_cast h)
  have tpos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  constructor
  · simp only [step, E7H1.F3]
    apply mul_le_mul_of_nonneg_left _ hB
    apply add_le_add_right
    calc 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1)^2)
        = (4 + 8 / (3 * ((p : ℚ) - 1))) / ((p : ℚ) - 1) := by
          field_simp [tpos.ne']; ring
      _ ≤ (401 / 100) / ((p : ℚ) - 1) := by
        apply div_le_div_of_nonneg_right _ tpos.le
        have hsml : (8 : ℚ) / (3 * ((p : ℚ) - 1)) ≤ 1 / 100 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
      _ ≤ (401 / 100) / (2310 * (k : ℚ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hlow
      _ ≤ blockGrowth k := by
        unfold blockGrowth reciprocal
        calc (401 / 100) / (2310 * (k : ℚ)) = ((401 / 100) / 2310) / k := by ring
          _ ≤ (1 / 576) / (k : ℚ) := div_le_div_of_nonneg_right (by norm_num) hkpos.le
          _ = 1 / (k : ℚ) / 576 := by ring
  · simp only [step, E7H1.F3]
    apply add_le_add_right
    refine (min_le_right _ _).trans ?_
    calc 4 * s.2.1 / (3 * ((p : ℚ) - 1)^2)
        ≤ 4 * s.2.1 / (3 * (2310 * (k : ℚ))^2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          gcongr
      _ = blockCost k * s.2.1 := by unfold blockCost reciprocal; ring

/-- The factor `1 - length * x` bounds the cumulative distortion from below
in the denominator when each step multiplies the second moment by at most `1 + x`. -/
private lemma fold_block_estimates (ps : List ℕ) (k : ℕ) (hk : 12 ≤ k)
    (hp : ∀ p ∈ ps, 2310 * k < p) (s : State) (hs : (0, 0, 0) ≤ s) :
    let t := ps.foldl step s
    t.2.1 * (1 - (ps.length : ℚ) * blockGrowth k) ≤ s.2.1 ∧
      t.2.2 ≤ s.2.2 + (ps.length : ℚ) * blockCost k * t.2.1 := by
  let x := blockGrowth k
  let y := blockCost k
  have hx : 0 ≤ x := div_nonneg (reciprocal_bounds hk).1.le (by norm_num)
  have hy : 0 ≤ y := by unfold y blockCost; positivity
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    have hp' := hp p List.mem_cons_self
    have h5 (q : ℕ) (hq : q ∈ p :: ps) : 5 ≤ q := by have := hp q hq; omega
    let u := step s p
    let t := ps.foldl step u
    have hsu : s ≤ u := le_step hs (h5 p List.mem_cons_self)
    have hu := hs.trans hsu
    have hst : s ≤ t := hsu.trans (fold_sublist (List.nil_sublist _) (fun q hq =>
      h5 q (List.mem_cons_of_mem _ hq)) hu le_rfl)
    have ht : 0 ≤ t.2.1 := (hs.trans hst).2.1
    have ⟨hB, hC⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) u hu
    have ⟨hB', hC'⟩ := step_block hk hp' hs
    change t.2.1 * (1 - ((p :: ps).length : ℚ) * x) ≤ s.2.1 ∧
      t.2.2 ≤ s.2.2 + ((p :: ps).length : ℚ) * y * t.2.1
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor
    · have hpos : 0 < 1 + x := by linarith
      have hfactor : (1 - ((ps.length : ℚ) + 1) * x) * (1 + x)
          ≤ 1 - (ps.length : ℚ) * x := by
        have hsq := mul_nonneg (show 0 ≤ (ps.length : ℚ) + 1 by positivity) (sq_nonneg x)
        nlinarith only [hsq]
      apply le_of_mul_le_mul_right _ hpos
      calc (t.2.1 * (1 - ((ps.length : ℚ) + 1) * x)) * (1 + x)
          = t.2.1 * ((1 - ((ps.length : ℚ) + 1) * x) * (1 + x)) := by ring
        _ ≤ t.2.1 * (1 - (ps.length : ℚ) * x) := mul_le_mul_of_nonneg_left hfactor ht
        _ ≤ u.2.1 := hB
        _ ≤ s.2.1 * (1 + x) := hB'
    · calc t.2.2 ≤ u.2.2 + (ps.length : ℚ) * y * t.2.1 := hC
        _ ≤ (s.2.2 + y * s.2.1) + (ps.length : ℚ) * y * t.2.1 := add_le_add_left hC' _
        _ ≤ (s.2.2 + y * t.2.1) + (ps.length : ℚ) * y * t.2.1 :=
          add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hst.2.1 hy) _) _
        _ = _ := by ring

private lemma block_estimates {ps : List ℕ} {k : ℕ} (hk : 12 ≤ k)
    (hps : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, p.Prime ∧ 2310 * k ≤ p ∧ p < 2310 * (k + 1))
    (s : State) (hs : (0, 0, 0) ≤ s) :
    let t := ps.foldl step s
    t.2.1 ≤ s.2.1 * (1 + 9 / 10 * reciprocal k) ∧
      t.2.2 ≤ s.2.2 + s.2.1 * reciprocal k ^ 2 / 7500 := by
  let t := ps.foldl step s
  let v := reciprocal k
  have ⟨hv, hvmax⟩ := reciprocal_bounds hk
  change 0 < v at hv
  change v ≤ 1 / 12 at hvmax
  have hp' (p : ℕ) (hm : p ∈ ps) : 2310 * k < p := by
    obtain ⟨hpr, hlo, _⟩ := hp p hm
    refine lt_of_le_of_ne hlo ?_
    intro he
    have hdiv : 2310 ∣ p := ⟨k, he.symm⟩
    rcases (Nat.dvd_prime hpr).mp hdiv with h | h <;> omega
  have ht : 0 ≤ t.2.1 := (fold_nonneg ps (fun p h => by have := hp' p h; omega) s hs).2.1
  have hB0 : 0 ≤ s.2.1 := hs.2.1
  have hlen : (ps.length : ℚ) ≤ 480 := by exact_mod_cast block_length k hk ps hps hp
  obtain ⟨hB, hC⟩ := fold_block_estimates ps k hk hp' s hs
  have hf : 0 < 1 - 5 / 6 * v := by linarith
  have hcount : (ps.length : ℚ) * blockGrowth k ≤ 5 / 6 * v := by
    have h := mul_le_mul_of_nonneg_right hlen (show 0 ≤ v / 576 by positivity)
    unfold blockGrowth
    change (ps.length : ℚ) * (v / 576) ≤ _
    linarith only [h]
  have hprod : 1 ≤ (1 - 5 / 6 * v) * (1 + 9 / 10 * v) := by
    have haux : 0 ≤ 1 / 15 - 3 / 4 * v := by linarith
    nlinarith only [mul_nonneg hv.le haux]
  have hBt : t.2.1 ≤ s.2.1 * (1 + 9 / 10 * v) := by
    apply le_of_mul_le_mul_right _ hf
    calc t.2.1 * (1 - 5 / 6 * v)
        ≤ t.2.1 * (1 - (ps.length : ℚ) * blockGrowth k) := by gcongr
      _ ≤ s.2.1 := hB
      _ ≤ s.2.1 * ((1 - 5 / 6 * v) * (1 + 9 / 10 * v)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod hB0
      _ = _ := by ring
  refine ⟨hBt, hC.trans ?_⟩
  apply add_le_add_right
  have hcap : (1 + 9 / 10 * v) ≤ (43 / 40 : ℚ) := by linarith
  calc (ps.length : ℚ) * blockCost k * t.2.1
      ≤ 480 * blockCost k * (s.2.1 * (1 + 9 / 10 * v)) := by
        have hcost : 0 ≤ blockCost k := by unfold blockCost; positivity
        gcongr
    _ ≤ 480 * blockCost k * (s.2.1 * (43 / 40)) := by
      have hcost : 0 ≤ blockCost k := by unfold blockCost; positivity
      gcongr
    _ ≤ s.2.1 * v^2 / 7500 := by
      have h : (480 * (4 / (3 * 2310 ^ 2)) * (43 / 40) : ℚ) ≤ 1 / 7500 := by norm_num
      change 480 * ((4 / (3 * 2310 ^ 2)) * v ^ 2) * (s.2.1 * (43 / 40)) ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hB0 (sq_nonneg v))]

private def potential (k : ℕ) (s : State) : ℚ := s.2.2 + s.2.1 * reciprocal k / 650

/-- The cost accumulated in a block is paid by the decrease of the second-moment reserve. -/
private lemma potential_le {ps : List ℕ} {k : ℕ} (hk : 12 ≤ k)
    (hps : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, p.Prime ∧ 2310 * k ≤ p ∧ p < 2310 * (k + 1))
    (s : State) (hs : (0, 0, 0) ≤ s) :
    potential (k + 1) (ps.foldl step s) ≤ potential k s := by
  let v := reciprocal k
  let w := reciprocal (k + 1)
  have ⟨hv, hvmax⟩ := reciprocal_bounds hk
  have hw : 0 < w := (reciprocal_bounds (by omega : 12 ≤ k + 1)).1
  have hB0 : 0 ≤ s.2.1 := hs.2.1
  have hvw : (1 + v) * w = v := by
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    dsimp [v, w, reciprocal]
    push_cast
    field_simp [hk0, hk1]
  have hratio : v * 6500 ≤ w * 7500 := by
    have h := mul_le_mul_of_nonneg_right (show 1 + v ≤ 13 / 12 by
      change v ≤ 1 / 12 at hvmax
      linarith) hw.le
    rw [hvw] at h
    linarith only [h, hw]
  have hpay : s.2.1 * v^2 / 7500 ≤ s.2.1 * v * w / 6500 := by
    have h : 0 ≤ s.2.1 * v := mul_nonneg hB0 hv.le
    nlinarith only [mul_le_mul_of_nonneg_left hratio h]
  let t := ps.foldl step s
  have ⟨hB, hC⟩ := block_estimates hk hps hp s hs
  change t.2.2 + t.2.1 * w / 650 ≤ s.2.2 + s.2.1 * v / 650
  calc t.2.2 + t.2.1 * w / 650
      ≤ (s.2.2 + s.2.1 * v^2 / 7500) + (s.2.1 * (1 + 9 / 10 * v)) * w / 650 := by
        apply add_le_add hC
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB hw.le) (by norm_num)
    _ ≤ (s.2.2 + s.2.1 * v * w / 6500) + (s.2.1 * (1 + 9 / 10 * v)) * w / 650 := by
      gcongr
    _ = s.2.2 + s.2.1 * ((1 + v) * w) / 650 := by ring
    _ = _ := by rw [hvw]

private lemma dropWhile_ge {ps : List ℕ} (hps : ps.Pairwise (· < ·)) {a p : ℕ}
    (hp : p ∈ ps.dropWhile (fun q => decide (q < a))) : a ≤ p := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    have ⟨hord, hqs⟩ := List.pairwise_cons.mp hps
    by_cases h : q < a
    · simp [h] at hp
      exact ih hqs hp
    · simp only [List.dropWhile_cons, decide_eq_true_eq, if_neg h, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · omega
      · exact (Nat.le_of_not_gt h).trans (hord _ hmem).le

private lemma tail_bound (n k : ℕ) (hk : 12 ≤ k) {ps : List ℕ}
    (hps : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, p.Prime ∧ 2310 * k ≤ p ∧ p < 2310 * (k + n))
    (s : State) (hs : (0, 0, 0) ≤ s) : (ps.foldl step s).2.2 ≤ potential k s := by
  induction n generalizing k ps s with
  | zero =>
    have hnil : ps = [] := by
      cases ps with
      | nil => rfl
      | cons p ps =>
        have h := (hp p List.mem_cons_self).2
        omega
    rw [hnil, List.foldl_nil, potential]
    have hb : 0 ≤ s.2.1 := hs.2.1
    have hv := (reciprocal_bounds hk).1
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    let test (p : ℕ) := decide (p < 2310 * (k + 1))
    let l := ps.takeWhile test
    let r := ps.dropWhile test
    have he : l ++ r = ps := List.takeWhile_append_dropWhile
    have hl := List.takeWhile_sublist (l := ps) test
    have hr := List.dropWhile_sublist (l := ps) test
    let t := l.foldl step s
    have hm (p : ℕ) (h : p ∈ l) : p.Prime ∧ 2310 * k ≤ p ∧ p < 2310 * (k + 1) := by
      have h0 := hp p (hl.subset h)
      exact ⟨h0.1, h0.2.1, of_decide_eq_true (List.mem_takeWhile_imp (p := test) (l := ps) h)⟩
    have ht : (0, 0, 0) ≤ t := fold_nonneg l (fun p h => by have := (hm p h).2.1; omega) s hs
    have hmr (p : ℕ) (h : p ∈ r) :
        p.Prime ∧ 2310 * (k + 1) ≤ p ∧ p < 2310 * (k + 1 + n) := by
      have h0 := hp p (hr.subset h)
      refine ⟨h0.1, dropWhile_ge hps h, ?_⟩
      have := h0.2.2
      omega
    rw [← he, List.foldl_append]
    exact (ih (k + 1) (by omega) (hps.sublist hr) hmr t ht).trans
      (potential_le hk (hps.sublist hl) hm s hs)

/-- The distortion budget is strictly below one for any increasing list of primes at least five. -/
theorem budget_lt_one (ps : List ℕ) (hps : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) : (ps.foldl step (1, 1, 0)).2.2 < 1 := by
  let test (p : ℕ) := decide (p < 27720)
  let l := ps.takeWhile test
  let r := ps.dropWhile test
  have he : l ++ r = ps := List.takeWhile_append_dropWhile
  have hl := List.takeWhile_sublist (l := ps) test
  have hr := List.dropWhile_sublist (l := ps) test
  let s := l.foldl step (1, 1, 0)
  have hm (p : ℕ) (h : p ∈ l) : p.Prime ∧ 5 ≤ p ∧ p < 27720 := by
    have h0 := hp p (hl.subset h)
    exact ⟨h0.1, h0.2, of_decide_eq_true (List.mem_takeWhile_imp (p := test) (l := ps) h)⟩
  have hnonneg : (0, 0, 0) ≤ s :=
    fold_nonneg l (fun p h => (hm p h).2.1) _ (by decide)
  have ⟨hB, hC⟩ := head_bound (hps.sublist hl) hm
  have hmr (p : ℕ) (h : p ∈ r) : p.Prime ∧ 2310 * 12 ≤ p ∧
      p < 2310 * (12 + ((r.max?).getD 0 + 1)) := by
    have h0 := hp p (hr.subset h)
    refine ⟨h0.1, dropWhile_ge hps h, ?_⟩
    have := List.le_max?_getD_of_mem (k := 0) h
    omega
  rw [← he, List.foldl_append]
  apply lt_of_le_of_lt (tail_bound _ 12 (by decide) (hps.sublist hr) hmr s hnonneg)
  calc
    potential 12 s ≤ (102 / 125 : ℚ) + 1030 * (1 / 12) / 650 := by
      apply add_le_add hC
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB (by norm_num [reciprocal])) (by norm_num)
    _ < 1 := by norm_num

end E7Budget

-- A prime factor of the common period occurs in some modulus, so it is at least five.
theorem OMA.solution : OMA.R_Erdos7_erdos_7_R1_H1_R1_H2_R2.H2 := by
  intro D r hD _
  apply E7H1.H1_proof D r hD
  apply E7Budget.budget_lt_one
  · exact (Finset.sortedLT_sort _).pairwise
  · intro p hp
    have hm := (Finset.mem_sort _).mp hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hm
    have hlcm : D.lcm id ∣ ∏ d ∈ D, d :=
      Finset.lcm_dvd fun d hd => Finset.dvd_prod_of_mem (fun x => x) hd
    obtain ⟨d, hd, hpd⟩ :=
      (Prime.dvd_finsetProd_iff hprime.prime _).mp ((Nat.dvd_of_mem_primeFactors hm).trans hlcm)
    obtain ⟨_, hodd, hthree⟩ := hD d hd
    refine ⟨hprime, ?_⟩
    have hn2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
    have hn3 : p ≠ 3 := by
      rintro rfl
      exact hthree hpd
    have hn4 : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬Nat.Prime 4) hprime
    have := hprime.two_le
    omega
