import OMAReductions.R_Erdos7_erdos_7_R1_H1_R1
import Mathlib

-- Step Erdos7.erdos_7.R1.H1.R1.H2: Hough--Nielsen Theorem 1 for moduli coprime to 6
-- Analytic distortion section E7H1 reused from merged proofs/Erdos7.erdos_7.R1.H1.R1.H2.R1.H1.lean (Apache-2.0, @prathameshnium).
-- Numeric bound E7Num (fixed-point sieve up to 2^14 + dyadic central-binomial geometric tail bound) proved below.


-- Step Erdos7.erdos_7.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos7.erdos_7.R1.H1.R1.H2.R1
-- Credit: @prathameshnium

/-!
# Hough--Nielsen via the distortion method (BBMST Theorems 3.1 and 3.2, `δ = 1/4`)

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

lemma wc_nonneg {a : ℚ} (h0 : 0 ≤ a) : 0 ≤ wc a := by
  unfold wc; split_ifs with h
  · exact le_refl _
  · push_neg at h
    have : 0 < a := by linarith
    have : 0 ≤ a - 1 / 4 := by linarith
    positivity

lemma wu_nonneg {a : ℚ} (h1 : a ≤ 1) : 0 ≤ wu a := by
  unfold wu; split_ifs with h
  · have : 0 < 1 - a := by linarith
    positivity
  · norm_num

lemma wc_le {a : ℚ} (h0 : 0 ≤ a) : wc a ≤ 4 / 3 := by
  unfold wc; split_ifs with h
  · norm_num
  · push_neg at h
    have ha : 0 < a := by linarith
    rw [div_le_iff₀ ha]; linarith

lemma wu_le {a : ℚ} : wu a ≤ 4 / 3 := by
  unfold wu; split_ifs with h
  · by_cases h0 : 1 - a ≤ 0
    · have : 1 / (1 - a) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) h0
      linarith
    · push_neg at h0
      rw [div_le_iff₀ h0]; linarith
  · exact le_refl _

lemma balance {a : ℚ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : a * wc a + (1 - a) * wu a = 1 := by
  unfold wc wu; split_ifs with h
  · have : 1 - a ≠ 0 := by linarith
    field_simp
    ring
  · push_neg at h
    have : a ≠ 0 := by linarith
    field_simp
    ring

lemma cmass_le_a {a : ℚ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : a * wc a ≤ a := by
  unfold wc; split_ifs with h
  · simp [h0]
  · push_neg at h
    have ha : a ≠ 0 := by linarith
    have : a * (4 / 3 * (a - 1 / 4) / a) = 4 / 3 * (a - 1 / 4) := by field_simp
    rw [this]; linarith

lemma cmass_le_sq {a : ℚ} (h0 : 0 ≤ a) : a * wc a ≤ 4 / 3 * a ^ 2 := by
  unfold wc; split_ifs with h
  · simp; positivity
  · push_neg at h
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
  push_neg at hcon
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
  | 0 => by simp <;> ring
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


namespace E7Num

def F3 (s : ℚ × ℚ × ℚ) (p : ℕ) : ℚ × ℚ × ℚ :=
  (s.1 * (1 + 4 / (3 * ((p : ℚ) - 1))),
   s.2.1 * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)),
   s.2.2 + min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2)))

def le3 (s t : ℚ × ℚ × ℚ) : Prop :=
  s.1 ≤ t.1 ∧ s.2.1 ≤ t.2.1 ∧ s.2.2 ≤ t.2.2

def nonneg3 (s : ℚ × ℚ × ℚ) : Prop :=
  0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2

lemma le3_refl (s : ℚ × ℚ × ℚ) : le3 s s := ⟨le_rfl, le_rfl, le_rfl⟩

lemma le3_trans {a b c : ℚ × ℚ × ℚ} (h1 : le3 a b) (h2 : le3 b c) : le3 a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

lemma nonneg3_of_le3 {s t : ℚ × ℚ × ℚ} (hs : nonneg3 s) (hst : le3 s t) : nonneg3 t :=
  ⟨hs.1.trans hst.1, hs.2.1.trans hst.2.1, hs.2.2.trans hst.2.2⟩

lemma fac1_ge_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ 1 + 4 / (3 * ((p : ℚ) - 1)) := by
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  have : 0 ≤ 4 / (3 * ((p : ℚ) - 1)) := by positivity
  linarith

lemma fac2_ge_one {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ 1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2) := by
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  have hp3 : (0 : ℚ) < 3 * (p : ℚ) - 1 := by linarith
  have : 0 ≤ 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2) := by positivity
  linarith

lemma F3_ge_self {s : ℚ × ℚ × ℚ} {p : ℕ} (hs : nonneg3 s) (hp : 2 ≤ p) : le3 s (F3 s p) := by
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp [F3]; nlinarith [fac1_ge_one hp, hs.1]
  · dsimp [F3]; nlinarith [fac2_ge_one hp, hs.2.1]
  · dsimp [F3]
    have hmin : 0 ≤ min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2)) := by
      refine le_min (div_nonneg hs.1 hp1.le) ?_
      have := hs.2.1
      positivity
    linarith

lemma F3_nonneg {s : ℚ × ℚ × ℚ} {p : ℕ} (hs : nonneg3 s) (hp : 2 ≤ p) : nonneg3 (F3 s p) :=
  nonneg3_of_le3 hs (F3_ge_self hs hp)

lemma F3_mono {s t : ℚ × ℚ × ℚ} {p : ℕ} (hst : le3 s t) (hp : 2 ≤ p) :
    le3 (F3 s p) (F3 t p) := by
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  refine ⟨?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right hst.1 (by linarith [fac1_ge_one hp])
  · exact mul_le_mul_of_nonneg_right hst.2.1 (by linarith [fac2_ge_one hp])
  · dsimp [F3]
    have h1 : s.1 / ((p : ℚ) - 1) ≤ t.1 / ((p : ℚ) - 1) :=
      div_le_div_of_nonneg_right hst.1 hp1.le
    have h2 : 4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2) ≤ 4 * t.2.1 / (3 * ((p : ℚ) - 1) ^ 2) :=
      div_le_div_of_nonneg_right (by linarith [hst.2.1]) (by positivity)
    linarith [hst.2.2, min_le_min h1 h2]

lemma foldl_F3_nonneg (l : List ℕ) (hl : ∀ p ∈ l, 2 ≤ p) {s : ℚ × ℚ × ℚ} (hs : nonneg3 s) :
    nonneg3 (l.foldl F3 s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons a t ih =>
    exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      (F3_nonneg hs (hl a (List.mem_cons_self ..)))

lemma foldl_F3_mono_sublist {l₁ l₂ : List ℕ} (hsub : l₁.Sublist l₂)
    (hl₂ : ∀ p ∈ l₂, 2 ≤ p) {s t : ℚ × ℚ × ℚ} (hs : nonneg3 s) (hst : le3 s t) :
    le3 (l₁.foldl F3 s) (l₂.foldl F3 t) := by
  induction hsub generalizing s t with
  | slnil => exact hst
  | cons a _ ih =>
    have ha := hl₂ a (List.mem_cons_self ..)
    have ht := nonneg3_of_le3 hs hst
    exact ih (fun p hp => hl₂ p (List.mem_cons_of_mem _ hp)) hs (le3_trans hst (F3_ge_self ht ha))
  | cons_cons a _ ih =>
    have ha := hl₂ a (List.mem_cons_self ..)
    exact ih (fun p hp => hl₂ p (List.mem_cons_of_mem _ hp))
      (F3_nonneg hs ha) (F3_mono hst ha)

lemma sublist_of_pairwise_lt {l₁ l₂ : List ℕ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hmem : ∀ x ∈ l₁, x ∈ l₂) : l₁.Sublist l₂ := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => exact List.Sublist.slnil
    | cons a _ => exact absurd (hmem a (List.mem_cons_self ..)) (by simp)
  | cons b bs ih =>
    cases l₁ with
    | nil => exact List.nil_sublist _
    | cons a as =>
      rw [List.pairwise_cons] at h1 h2
      have ha : a = b ∨ a ∈ bs := List.mem_cons.mp (hmem a (List.mem_cons_self ..))
      rcases ha with rfl | habs
      · refine List.Sublist.cons_cons a (ih h1.2 h2.2 fun x hx => ?_)
        rcases List.mem_cons.mp (hmem x (List.mem_cons_of_mem _ hx)) with rfl | hxbs
        · exact absurd (h1.1 x hx) (lt_irrefl _)
        · exact hxbs
      · have hba : b < a := h2.1 a habs
        refine List.Sublist.cons b (ih (List.pairwise_cons.mpr h1) h2.2 fun x hx => ?_)
        rcases List.mem_cons.mp (hmem x hx) with hxb | hxbs
        · subst hxb
          rcases List.mem_cons.mp hx with hxa | hxa
          · subst hxa; exact absurd hba (lt_irrefl _)
          · exact absurd (lt_trans hba (h1.1 _ hxa)) (lt_irrefl _)
        · exact hxbs

lemma split_pairwise_lt (M : ℕ) {ps : List ℕ} (hps : ps.Pairwise (· < ·)) :
    ps = ps.filter (fun x => decide (x ≤ M)) ++ ps.filter (fun x => decide (M < x)) := by
  induction ps with
  | nil => rfl
  | cons a as ih =>
    rw [List.pairwise_cons] at hps
    by_cases ha : a ≤ M
    · simp only [List.filter_cons, decide_eq_true ha, decide_eq_false (by omega : ¬ M < a)]
      exact congrArg (a :: ·) (ih hps.2)
    · have ha' : M < a := by omega
      have hlo : as.filter (fun x => decide (x ≤ M)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have := hps.1 x hx
        simp; omega
      have hhi : as.filter (fun x => decide (M < x)) = as := by
        rw [List.filter_eq_self]
        intro x hx
        have := hps.1 x hx
        simp; omega
      simp [decide_eq_false ha, decide_eq_true ha', hlo, hhi]

/-! ### Part A: Sieve up to 2^14 and fixed-point upper-bound fold -/

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

def isCandidate (n : ℕ) : Bool :=
  if n < 5 then false
  else if n ≤ 127 then smallPrimes.contains n
  else if n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0 ||
          n % 11 == 0 || n % 13 == 0 || n % 17 == 0 || n % 19 == 0 ||
          n % 23 == 0 || n % 29 == 0 || n % 31 == 0 || n % 37 == 0 ||
          n % 41 == 0 || n % 43 == 0 || n % 47 == 0 || n % 53 == 0 ||
          n % 59 == 0 || n % 61 == 0 || n % 67 == 0 || n % 71 == 0 ||
          n % 73 == 0 || n % 79 == 0 || n % 83 == 0 || n % 89 == 0 ||
          n % 97 == 0 || n % 101 == 0 || n % 103 == 0 || n % 107 == 0 ||
          n % 109 == 0 || n % 113 == 0 || n % 127 == 0 then false
  else true

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma cdiv_ge {a b : ℕ} (hb : 0 < b) : (a : ℚ) / (b : ℚ) ≤ (cdiv a b : ℚ) := by
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbQ]
  have h1 : a ≤ cdiv a b * b := by
    unfold cdiv
    have hdm := Nat.div_add_mod (a + b - 1) b
    rw [Nat.mul_comm] at hdm
    have hlt := Nat.mod_lt (a + b - 1) hb
    omega
  exact_mod_cast h1

def F3_hi (s : ℕ × ℕ × ℕ) (p : ℕ) : ℕ × ℕ × ℕ :=
  let m := p - 1
  let a' := cdiv (s.1 * (3 * m + 4)) (3 * m)
  let b' := cdiv (s.2.1 * (3 * m * m + 4 * (3 * p - 1))) (3 * m * m)
  let t1 := cdiv s.1 m
  let t2 := cdiv (4 * s.2.1) (3 * m * m)
  (a', b', s.2.2 + min t1 t2)

def scale (u : ℕ × ℕ × ℕ) : ℚ × ℚ × ℚ :=
  ((u.1 : ℚ) / 1000000, (u.2.1 : ℚ) / 1000000, (u.2.2 : ℚ) / 1000000)

lemma F3_le_F3_hi {s : ℚ × ℚ × ℚ} {u : ℕ × ℕ × ℕ} {p : ℕ}
    (hsu : le3 s (scale u)) (hp : 5 ≤ p) :
    le3 (F3 s p) (scale (F3_hi u p)) := by
  have hp1 : 1 ≤ p := by omega
  have hm_pos : 0 < p - 1 := by omega
  have hmQ : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub hp1]; simp
  have hp3Q : ((3 * p - 1 : ℕ) : ℚ) = 3 * (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * p)]; push_cast; rfl
  have hmQ_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (5 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  have hD : (0 : ℚ) < 1000000 := by norm_num
  have hsu1 : s.1 ≤ (u.1 : ℚ) / 1000000 := hsu.1
  have hsu2 : s.2.1 ≤ (u.2.1 : ℚ) / 1000000 := hsu.2.1
  have hsu3 : s.2.2 ≤ (u.2.2 : ℚ) / 1000000 := hsu.2.2
  refine ⟨?_, ?_, ?_⟩
  · dsimp [F3, scale, F3_hi]
    have h1 : s.1 * (1 + 4 / (3 * ((p : ℚ) - 1))) ≤
        ((u.1 : ℚ) / 1000000) * (1 + 4 / (3 * ((p : ℚ) - 1))) :=
      mul_le_mul_of_nonneg_right hsu1 (by linarith [fac1_ge_one (by omega : 2 ≤ p)])
    have h2 : ((u.1 : ℚ) / 1000000) * (1 + 4 / (3 * ((p : ℚ) - 1))) =
        ((u.1 * (3 * (p - 1) + 4) : ℕ) : ℚ) / ((3 * (p - 1) : ℕ) : ℚ) / 1000000 := by
      push_cast [hmQ]
      field_simp
    have h3 : ((u.1 * (3 * (p - 1) + 4) : ℕ) : ℚ) / ((3 * (p - 1) : ℕ) : ℚ) ≤
        (cdiv (u.1 * (3 * (p - 1) + 4)) (3 * (p - 1)) : ℚ) :=
      cdiv_ge (by omega)
    exact h1.trans (by rw [h2]; exact div_le_div_of_nonneg_right h3 hD.le)
  · dsimp [F3, scale, F3_hi]
    have h1 : s.2.1 * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)) ≤
        ((u.2.1 : ℚ) / 1000000) * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)) :=
      mul_le_mul_of_nonneg_right hsu2 (by linarith [fac2_ge_one (by omega : 2 ≤ p)])
    have h2 : ((u.2.1 : ℚ) / 1000000) * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)) =
        ((u.2.1 * (3 * (p - 1) * (p - 1) + 4 * (3 * p - 1)) : ℕ) : ℚ) /
          ((3 * (p - 1) * (p - 1) : ℕ) : ℚ) / 1000000 := by
      push_cast [hmQ, hp3Q]
      field_simp
    have h3 : ((u.2.1 * (3 * (p - 1) * (p - 1) + 4 * (3 * p - 1)) : ℕ) : ℚ) /
          ((3 * (p - 1) * (p - 1) : ℕ) : ℚ) ≤
        (cdiv (u.2.1 * (3 * (p - 1) * (p - 1) + 4 * (3 * p - 1))) (3 * (p - 1) * (p - 1)) : ℚ) :=
      cdiv_ge (by positivity)
    exact h1.trans (by rw [h2]; exact div_le_div_of_nonneg_right h3 hD.le)
  · dsimp [F3, scale, F3_hi]
    have ht1 : s.1 / ((p : ℚ) - 1) ≤ (cdiv u.1 (p - 1) : ℚ) / 1000000 := by
      calc s.1 / ((p : ℚ) - 1)
          ≤ ((u.1 : ℚ) / 1000000) / ((p : ℚ) - 1) := div_le_div_of_nonneg_right hsu1 hmQ_pos.le
        _ = (u.1 : ℚ) / ((p - 1 : ℕ) : ℚ) / 1000000 := by rw [hmQ]; ring
        _ ≤ (cdiv u.1 (p - 1) : ℚ) / 1000000 :=
            div_le_div_of_nonneg_right (cdiv_ge hm_pos) hD.le
    have ht2 : 4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2) ≤
        (cdiv (4 * u.2.1) (3 * (p - 1) * (p - 1)) : ℚ) / 1000000 := by
      calc 4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2)
          ≤ 4 * ((u.2.1 : ℚ) / 1000000) / (3 * ((p : ℚ) - 1) ^ 2) :=
            div_le_div_of_nonneg_right (by linarith [hsu2]) (by positivity)
        _ = ((4 * u.2.1 : ℕ) : ℚ) / ((3 * (p - 1) * (p - 1) : ℕ) : ℚ) / 1000000 := by
            push_cast [hmQ]; ring
        _ ≤ (cdiv (4 * u.2.1) (3 * (p - 1) * (p - 1)) : ℚ) / 1000000 :=
            div_le_div_of_nonneg_right (cdiv_ge (by positivity)) hD.le
    have hmin : min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2)) ≤
        min (cdiv u.1 (p - 1) : ℚ) (cdiv (4 * u.2.1) (3 * (p - 1) * (p - 1)) : ℚ) / 1000000 := by
      rw [← min_div_div_right hD.le]
      exact min_le_min ht1 ht2
    push_cast
    rw [add_div]
    linarith [hsu3, hmin]

lemma foldl_F3_le_hi (l : List ℕ) (hl : ∀ p ∈ l, 5 ≤ p)
    {s : ℚ × ℚ × ℚ} {u : ℕ × ℕ × ℕ} (hsu : le3 s (scale u)) :
    le3 (l.foldl F3 s) (scale (l.foldl F3_hi u)) := by
  induction l generalizing s u with
  | nil => exact hsu
  | cons a t ih =>
    have ha := hl a (List.mem_cons_self ..)
    exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) (F3_le_F3_hi hsu ha)

def foldBlock (lo : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, s => if isCandidate lo then F3_hi s lo else s
  | d + 1, s => foldBlock (lo + 2 ^ d) d (foldBlock lo d s)

lemma foldBlock_eq_foldl (lo d : ℕ) (u : ℕ × ℕ × ℕ) :
    foldBlock lo d u = ((List.range' lo (2 ^ d)).filter isCandidate).foldl F3_hi u := by
  induction d generalizing lo u with
  | zero =>
    simp only [foldBlock, pow_zero, List.range'_one, List.filter_cons, List.filter_nil]
    cases isCandidate lo <;> rfl
  | succ d ih =>
    have hr : List.range' lo (2 ^ (d + 1)) =
        List.range' lo (2 ^ d) ++ List.range' (lo + 2 ^ d) (2 ^ d) := by
      have hlen : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      rw [hlen]
      have h := List.range'_append (s := lo) (m := 2 ^ d) (n := 2 ^ d) (step := 1)
      rw [Nat.one_mul] at h
      exact h.symm
    rw [foldBlock, hr, List.filter_append, List.foldl_append, ih, ih]

lemma isCandidate_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : isCandidate p = true := by
  have hsmall_div : ∀ n < 128, 2 ≤ n → smallPrimes.contains n = false →
      smallPrimes.any (fun q => decide (q < n) && (n % q == 0)) = true := by decide
  have hsmall_ge2 : ∀ q ∈ smallPrimes, 2 ≤ q := by decide
  have hsmall_le127 : ∀ q ∈ smallPrimes, q ≤ 127 := by decide
  unfold isCandidate
  have h1 : ¬ p < 5 := by omega
  simp only [h1, ↓reduceIte]
  by_cases h2 : p ≤ 127
  · simp only [h2, ↓reduceIte]
    by_contra hc
    have hcf : smallPrimes.contains p = false := Bool.eq_false_iff.mpr hc
    have hany := hsmall_div p (by omega) hp.two_le hcf
    rw [List.any_eq_true] at hany
    obtain ⟨q, hqmem, hqprop⟩ := hany
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hqprop
    have hq2 := hsmall_ge2 q hqmem
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hqprop.2
    rcases hp.eq_one_or_self_of_dvd q hdvd with h | h <;> omega
  · simp only [h2, ↓reduceIte]
    have hnd : ∀ q : ℕ, 2 ≤ q → q ≤ 127 → p % q ≠ 0 := by
      intro q hq2 hq127 hmod
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    have hb : ∀ q : ℕ, 2 ≤ q → q ≤ 127 → (p % q == 0) = false := fun q hq2 hq127 =>
      beq_false_of_ne (hnd q hq2 hq127)
    simp only [hb 2 (by omega) (by omega), hb 3 (by omega) (by omega),
      hb 5 (by omega) (by omega), hb 7 (by omega) (by omega),
      hb 11 (by omega) (by omega), hb 13 (by omega) (by omega),
      hb 17 (by omega) (by omega), hb 19 (by omega) (by omega),
      hb 23 (by omega) (by omega), hb 29 (by omega) (by omega),
      hb 31 (by omega) (by omega), hb 37 (by omega) (by omega),
      hb 41 (by omega) (by omega), hb 43 (by omega) (by omega),
      hb 47 (by omega) (by omega), hb 53 (by omega) (by omega),
      hb 59 (by omega) (by omega), hb 61 (by omega) (by omega),
      hb 67 (by omega) (by omega), hb 71 (by omega) (by omega),
      hb 73 (by omega) (by omega), hb 79 (by omega) (by omega),
      hb 83 (by omega) (by omega), hb 89 (by omega) (by omega),
      hb 97 (by omega) (by omega), hb 101 (by omega) (by omega),
      hb 103 (by omega) (by omega), hb 107 (by omega) (by omega),
      hb 109 (by omega) (by omega), hb 113 (by omega) (by omega),
      hb 127 (by omega) (by omega), Bool.or_false, Bool.false_eq_true, ↓reduceIte]

lemma five_le_of_isCandidate {n : ℕ} (h : isCandidate n = true) : 5 ≤ n := by
  unfold isCandidate at h
  by_contra hlt
  have : n < 5 := by omega
  simp [this] at h

set_option maxRecDepth 8192 in
lemma chunk0 : foldBlock 0 10 (1000000, 1000000, 0) = (6490917, 220676533, 757629) := rfl
set_option maxRecDepth 8192 in
lemma chunk1 : foldBlock 1024 10 (6490917, 220676533, 757629) = (7352019, 320602849, 780834) := rfl
set_option maxRecDepth 8192 in
lemma chunk2 : foldBlock 2048 10 (7352019, 320602849, 780834) = (7875761, 394085645, 790686) := rfl
set_option maxRecDepth 8192 in
lemma chunk3 : foldBlock 3072 10 (7875761, 394085645, 790686) = (8252457, 453357683, 796305) := rfl
set_option maxRecDepth 8192 in
lemma chunk4 : foldBlock 4096 10 (8252457, 453357683, 796305) = (8547087, 503650617, 800015) := rfl
set_option maxRecDepth 8192 in
lemma chunk5 : foldBlock 5120 10 (8547087, 503650617, 800015) = (8785144, 546900789, 802631) := rfl
set_option maxRecDepth 8192 in
lemma chunk6 : foldBlock 6144 10 (8785144, 546900789, 802631) = (8990564, 586154302, 804659) := rfl
set_option maxRecDepth 8192 in
lemma chunk7 : foldBlock 7168 10 (8990564, 586154302, 804659) = (9167466, 621424329, 806250) := rfl
set_option maxRecDepth 8192 in
lemma chunk8 : foldBlock 8192 10 (9167466, 621424329, 806250) = (9329129, 654867880, 807592) := rfl
set_option maxRecDepth 8192 in
lemma chunk9 : foldBlock 9216 10 (9329129, 654867880, 807592) = (9473860, 685807286, 808707) := rfl
set_option maxRecDepth 8192 in
lemma chunk10 : foldBlock 10240 10 (9473860, 685807286, 808707) = (9601884, 713975116, 809632) := rfl
set_option maxRecDepth 8192 in
lemma chunk11 : foldBlock 11264 10 (9601884, 713975116, 809632) = (9718887, 740380959, 810428) := rfl
set_option maxRecDepth 8192 in
lemma chunk12 : foldBlock 12288 10 (9718887, 740380959, 810428) = (9832101, 766543264, 811172) := rfl
set_option maxRecDepth 8192 in
lemma chunk13 : foldBlock 13312 10 (9832101, 766543264, 811172) = (9928576, 789315711, 811778) := rfl
set_option maxRecDepth 8192 in
lemma chunk14 : foldBlock 14336 10 (9928576, 789315711, 811778) = (10029907, 813715495, 812368) := rfl
set_option maxRecDepth 8192 in
lemma chunk15 : foldBlock 15360 10 (10029907, 813715495, 812368) = (10119785, 835772937, 812898) := rfl

lemma foldBlock_step (lo d : ℕ) (s : ℕ × ℕ × ℕ) :
    foldBlock lo (d + 1) s = foldBlock (lo + 2 ^ d) d (foldBlock lo d s) := rfl

lemma foldBlock_14_eq :
    foldBlock 0 14 (1000000, 1000000, 0) = (10119785, 835772937, 812898) := by
  rw [foldBlock_step 0 13, foldBlock_step 0 12, foldBlock_step 0 11, foldBlock_step 0 10]
  norm_num only
  rw [chunk0, chunk1, foldBlock_step 2048 10]
  norm_num only
  rw [chunk2, chunk3, foldBlock_step 4096 11, foldBlock_step 4096 10]
  norm_num only
  rw [chunk4, chunk5, foldBlock_step 6144 10]
  norm_num only
  rw [chunk6, chunk7, foldBlock_step 8192 12, foldBlock_step 8192 11, foldBlock_step 8192 10]
  norm_num only
  rw [chunk8, chunk9, foldBlock_step 10240 10]
  norm_num only
  rw [chunk10, chunk11, foldBlock_step 12288 11, foldBlock_step 12288 10]
  norm_num only
  rw [chunk12, chunk13, foldBlock_step 14336 10]
  norm_num only
  rw [chunk14, chunk15]

/-! ### Part B: Dyadic tail bound for primes > 2^14 -/

lemma coprime_list_prod {p : ℕ} {l : List ℕ} (h : ∀ q ∈ l, Nat.Coprime p q) :
    Nat.Coprime p l.prod := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons]
    exact (h q (List.mem_cons_self ..)).mul_right
      (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

lemma prime_list_prod_dvd_choose (X : ℕ) (l : List ℕ)
    (hl_nd : l.Nodup) (hl_p : ∀ p ∈ l, p.Prime ∧ X < p ∧ p ≤ 2 * X) :
    l.prod ∣ Nat.choose (2 * X) X := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at hl_nd
    have hp := hl_p p (List.mem_cons_self ..)
    have hps_dvd := ih hl_nd.2 (fun q hq => hl_p q (List.mem_cons_of_mem _ hq))
    have hp_dvd : p ∣ Nat.choose (2 * X) X := by
      have h1 : p ∣ (2 * X).factorial := hp.1.dvd_factorial.mpr hp.2.2
      have h2 : ¬ p ∣ X.factorial := fun h => by
        have := hp.1.dvd_factorial.mp h
        omega
      have heq := Nat.choose_mul_factorial_mul_factorial (show X ≤ 2 * X by omega)
      have hsub : 2 * X - X = X := by omega
      rw [hsub] at heq
      rw [← heq] at h1
      rcases hp.1.dvd_mul.mp h1 with h1' | h1'
      · rcases hp.1.dvd_mul.mp h1' with hc | hf
        · exact hc
        · exact absurd hf h2
      · exact absurd h1' h2
    have hcop : Nat.Coprime p ps.prod := coprime_list_prod fun q hq => by
      have hq' := hl_p q (List.mem_cons_of_mem _ hq)
      have hne : p ≠ q := fun heq => hl_nd.1 (heq ▸ hq)
      exact (Nat.coprime_primes hp.1 hq'.1).mpr hne
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hps_dvd

lemma prime_block_count (k : ℕ) (l : List ℕ)
    (hl_nd : l.Nodup) (hl_p : ∀ p ∈ l, p.Prime ∧ 2 ^ k < p ∧ p ≤ 2 ^ (k + 1)) :
    k * l.length ≤ 2 * 2 ^ k := by
  have hprod_dvd : l.prod ∣ Nat.choose (2 * 2 ^ k) (2 ^ k) :=
    prime_list_prod_dvd_choose (2 ^ k) l hl_nd (fun p hp => by
      have := hl_p p hp
      refine ⟨this.1, this.2.1, ?_⟩
      simpa [pow_succ, mul_comm] using this.2.2)
  have hchoose_pos : 0 < Nat.choose (2 * 2 ^ k) (2 ^ k) :=
    Nat.choose_pos (by omega)
  have hchoose_le : Nat.choose (2 * 2 ^ k) (2 ^ k) ≤ 2 ^ (2 * 2 ^ k) := by
    have hsum := Nat.sum_range_choose (2 * 2 ^ k)
    have hmem : 2 ^ k ∈ Finset.range (2 * 2 ^ k + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => Nat.choose (2 * 2 ^ k) i)
      (fun _ _ => Nat.zero_le _) hmem
    linarith
  have hprod_le : l.prod ≤ 2 ^ (2 * 2 ^ k) :=
    (Nat.le_of_dvd hchoose_pos hprod_dvd).trans hchoose_le
  have hpow_le : (2 ^ k) ^ l.length ≤ l.prod := by
    clear hprod_dvd hprod_le hchoose_pos hchoose_le hl_nd
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.length_cons, pow_succ', List.prod_cons]
      have hp := (hl_p p (List.mem_cons_self ..)).2.1
      have hih := ih (fun q hq => hl_p q (List.mem_cons_of_mem _ hq))
      exact Nat.mul_le_mul (le_of_lt hp) hih
  have h2pow : 2 ^ (k * l.length) ≤ 2 ^ (2 * 2 ^ k) := by
    rw [pow_mul]
    exact hpow_le.trans hprod_le
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2pow

lemma fac2_le_block {k p : ℕ} (hk : 14 ≤ k) (hp : 2 ^ k < p) :
    1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2) ≤
      1 + 4001 / (1000 * (2 ^ k : ℚ)) := by
  have hX : (16384 : ℚ) ≤ (2 ^ k : ℚ) := by
    have : (2 : ℕ) ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  have hXpos : (0 : ℚ) < (2 ^ k : ℚ) := by positivity
  have hm : (2 ^ k : ℚ) ≤ (p : ℚ) - 1 := by
    have : 2 ^ k + 1 ≤ p := hp
    have : ((2 ^ k : ℕ) : ℚ) + 1 ≤ (p : ℚ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hmpos : (0 : ℚ) < (p : ℚ) - 1 := lt_of_lt_of_le hXpos hm
  have hrew : 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2) =
      4 / ((p : ℚ) - 1) + 8 / (3 * ((p : ℚ) - 1) ^ 2) := by
    field_simp
    ring
  rw [hrew]
  have h1 : 4 / ((p : ℚ) - 1) ≤ 4 / (2 ^ k : ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) hXpos hm
  have h2 : 8 / (3 * ((p : ℚ) - 1) ^ 2) ≤ 8 / (3 * (2 ^ k : ℚ) ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have := pow_le_pow_left₀ hXpos.le hm 2
    linarith
  have h3 : 8 / (3 * (2 ^ k : ℚ) ^ 2) ≤ 1 / (1000 * (2 ^ k : ℚ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h4 : 4 / (2 ^ k : ℚ) + 1 / (1000 * (2 ^ k : ℚ)) = 4001 / (1000 * (2 ^ k : ℚ)) := by
    field_simp
    ring
  linarith

lemma block_pow_le {k m : ℕ} (hk : 14 ≤ k) (hkm : k * m ≤ 2 * 2 ^ k) :
    (1 + 4001 / (1000 * (2 ^ k : ℚ))) ^ m ≤ (((k : ℚ) + 1) / (k : ℚ)) ^ 9 := by
  have hkR : (14 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hXR : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  have h1 : (1 + 4001 / (1000 * (2 : ℝ) ^ k)) ^ m ≤
      Real.exp ((m : ℝ) * (4001 / (1000 * (2 : ℝ) ^ k))) := by
    calc (1 + 4001 / (1000 * (2 : ℝ) ^ k)) ^ m
        ≤ (Real.exp (4001 / (1000 * (2 : ℝ) ^ k))) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4001 / (1000 * (2 : ℝ) ^ k))]) m
      _ = Real.exp ((m : ℝ) * (4001 / (1000 * (2 : ℝ) ^ k))) := by
          rw [← Real.exp_nat_mul]
  have hkmR : (k : ℝ) * (m : ℝ) ≤ 2 * (2 : ℝ) ^ k := by exact_mod_cast hkm
  have hexp_arg : (m : ℝ) * (4001 / (1000 * (2 : ℝ) ^ k)) ≤ (9 : ℕ) * (9 / (10 * (k : ℝ))) := by
    have hm_le : (m : ℝ) ≤ 2 * (2 : ℝ) ^ k / (k : ℝ) := (le_div_iff₀ hkpos).mpr (by linarith)
    calc (m : ℝ) * (4001 / (1000 * (2 : ℝ) ^ k))
        ≤ (2 * (2 : ℝ) ^ k / (k : ℝ)) * (4001 / (1000 * (2 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = 8002 / (1000 * (k : ℝ)) := by field_simp; ring
      _ ≤ (9 : ℕ) * (9 / (10 * (k : ℝ))) := by
          push_cast
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  have h2 : Real.exp ((m : ℝ) * (4001 / (1000 * (2 : ℝ) ^ k))) ≤ (Real.exp (9 / (10 * (k : ℝ)))) ^ 9 := by
    calc Real.exp ((m : ℝ) * (4001 / (1000 * (2 : ℝ) ^ k)))
        ≤ Real.exp ((9 : ℕ) * (9 / (10 * (k : ℝ)))) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp (9 / (10 * (k : ℝ)))) ^ 9 := Real.exp_nat_mul _ 9
  have h3 : Real.exp (9 / (10 * (k : ℝ))) ≤ ((k : ℝ) + 1) / (k : ℝ) := by
    have hpos : (0 : ℝ) < 1 - 9 / (10 * (k : ℝ)) := by
      have : 9 / (10 * (k : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hneg := Real.add_one_le_exp (-(9 / (10 * (k : ℝ))))
    have hinv : Real.exp (9 / (10 * (k : ℝ))) ≤ 1 / (1 - 9 / (10 * (k : ℝ))) := by
      rw [le_div_iff₀ hpos]
      calc Real.exp (9 / (10 * (k : ℝ))) * (1 - 9 / (10 * (k : ℝ)))
          ≤ Real.exp (9 / (10 * (k : ℝ))) * Real.exp (-(9 / (10 * (k : ℝ)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrat : 1 / (1 - 9 / (10 * (k : ℝ))) ≤ ((k : ℝ) + 1) / (k : ℝ) := by
      rw [div_le_div_iff₀ hpos hkpos]
      have hmul : (1 - 9 / (10 * (k : ℝ))) * (10 * (k : ℝ)) = 10 * (k : ℝ) - 9 := by
        field_simp
      nlinarith
    exact hinv.trans hrat
  exact h1.trans (h2.trans (pow_le_pow_left₀ (Real.exp_pos _).le h3 9))

lemma block_fold_bound (k : ℕ) (hk : 14 ≤ k) (l : List ℕ)
    (hl : ∀ p ∈ l, 2 ^ k < p) {s : ℚ × ℚ × ℚ} (hs : nonneg3 s) :
    let q : ℚ := 1 + 4001 / (1000 * (2 ^ k : ℚ))
    (l.foldl F3 s).2.1 ≤ s.2.1 * q ^ l.length ∧
    (l.foldl F3 s).2.2 ≤ s.2.2 + (l.length : ℚ) * (4 * (s.2.1 * q ^ l.length) / (3 * (2 ^ k : ℚ) ^ 2)) := by
  intro q
  have hq1 : 1 ≤ q := by
    dsimp [q]
    have : (0 : ℚ) ≤ 4001 / (1000 * (2 ^ k : ℚ)) := by positivity
    linarith
  have hXpos : (0 : ℚ) < (2 ^ k : ℚ) := by positivity
  induction l generalizing s with
  | nil => simp
  | cons p ps ih =>
    have hp : 2 ^ k < p := hl p (List.mem_cons_self ..)
    have hp2 : 2 ≤ p := by
      have : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    have hfac := fac2_le_block hk hp
    have hb_step : (F3 s p).2.1 ≤ s.2.1 * q :=
      mul_le_mul_of_nonneg_left hfac hs.2.1
    have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (F3_nonneg hs hp2)
    have hb_all : (ps.foldl F3 (F3 s p)).2.1 ≤ s.2.1 * q ^ (ps.length + 1) := by
      calc (ps.foldl F3 (F3 s p)).2.1
          ≤ (F3 s p).2.1 * q ^ ps.length := hih.1
        _ ≤ (s.2.1 * q) * q ^ ps.length := mul_le_mul_of_nonneg_right hb_step (by positivity)
        _ = s.2.1 * q ^ (ps.length + 1) := by ring
    refine ⟨by simpa using hb_all, ?_⟩
    have hm : (2 ^ k : ℚ) ≤ (p : ℚ) - 1 := by
      have : 2 ^ k + 1 ≤ p := hp
      have : ((2 ^ k : ℕ) : ℚ) + 1 ≤ (p : ℚ) := by exact_mod_cast this
      push_cast at this
      linarith
    have hs_step : (F3 s p).2.2 ≤ s.2.2 + 4 * s.2.1 / (3 * (2 ^ k : ℚ) ^ 2) := by
      dsimp [F3]
      have hmin : min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2)) ≤
          4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2) := min_le_right _ _
      have hden : 4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2) ≤ 4 * s.2.1 / (3 * (2 ^ k : ℚ) ^ 2) := by
        apply div_le_div_of_nonneg_left (by linarith [hs.2.1]) (by positivity)
        have := pow_le_pow_left₀ hXpos.le hm 2
        linarith
      linarith
    have h1q : 1 ≤ q ^ (ps.length + 1) := one_le_pow₀ hq1
    have hterm1 : 4 * s.2.1 / (3 * (2 ^ k : ℚ) ^ 2) ≤
        4 * (s.2.1 * q ^ (ps.length + 1)) / (3 * (2 ^ k : ℚ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := mul_le_mul_of_nonneg_left h1q hs.2.1
      linarith
    have hterm2 : (ps.length : ℚ) * (4 * ((F3 s p).2.1 * q ^ ps.length) / (3 * (2 ^ k : ℚ) ^ 2)) ≤
        (ps.length : ℚ) * (4 * (s.2.1 * q ^ (ps.length + 1)) / (3 * (2 ^ k : ℚ) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hmul : (F3 s p).2.1 * q ^ ps.length ≤ s.2.1 * q ^ (ps.length + 1) := by
        calc (F3 s p).2.1 * q ^ ps.length
            ≤ (s.2.1 * q) * q ^ ps.length := mul_le_mul_of_nonneg_right hb_step (by positivity)
          _ = s.2.1 * q ^ (ps.length + 1) := by ring
      linarith
    simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hih.2, hs_step, hterm1, hterm2]

def T (j : ℕ) : ℚ :=
  (8 * 836 : ℚ) / (3 * (j : ℚ) * (2 ^ j : ℚ)) * (((j : ℚ) + 1) / 14) ^ 9

lemma T_nonneg (j : ℕ) : 0 ≤ T j := by
  unfold T
  positivity

lemma T_step {j : ℕ} (hj : 14 ≤ j) : T (j + 1) ≤ (9 / 10 : ℚ) * T j := by
  unfold T
  have hjQ : (14 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
  have h1 : (j : ℚ) / ((j : ℚ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h2 : (((j : ℚ) + 2) / ((j : ℚ) + 1)) ≤ 16 / 15 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h3 : (((j : ℚ) + 2) / ((j : ℚ) + 1)) ^ 9 / 2 ≤ 9 / 10 := by
    have hpow : (((j : ℚ) + 2) / ((j : ℚ) + 1)) ^ 9 ≤ (16 / 15 : ℚ) ^ 9 :=
      pow_le_pow_left₀ (by positivity) h2 9
    have hnum : (16 / 15 : ℚ) ^ 9 / 2 ≤ 9 / 10 := by norm_num
    linarith
  have hrel : (8 * 836 : ℚ) / (3 * ((j + 1 : ℕ) : ℚ) * (2 ^ (j + 1) : ℚ)) *
        ((((j + 1 : ℕ) : ℚ) + 1) / 14) ^ 9 =
      ((8 * 836 : ℚ) / (3 * (j : ℚ) * (2 ^ j : ℚ)) * (((j : ℚ) + 1) / 14) ^ 9) *
        (((j : ℚ) / ((j : ℚ) + 1)) * ((((j : ℚ) + 2) / ((j : ℚ) + 1)) ^ 9 / 2)) := by
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [hrel]
  have hTnn : 0 ≤ (8 * 836 : ℚ) / (3 * (j : ℚ) * (2 ^ j : ℚ)) * (((j : ℚ) + 1) / 14) ^ 9 := by
    positivity
  have hprod : ((j : ℚ) / ((j : ℚ) + 1)) * ((((j : ℚ) + 2) / ((j : ℚ) + 1)) ^ 9 / 2) ≤ 9 / 10 := by
    calc ((j : ℚ) / ((j : ℚ) + 1)) * ((((j : ℚ) + 2) / ((j : ℚ) + 1)) ^ 9 / 2)
        ≤ 1 * (9 / 10) := mul_le_mul h1 h3 (by positivity) (by norm_num)
      _ = 9 / 10 := one_mul _
  calc _ ≤ ((8 * 836 : ℚ) / (3 * (j : ℚ) * (2 ^ j : ℚ)) * (((j : ℚ) + 1) / 14) ^ 9) * (9 / 10) :=
        mul_le_mul_of_nonneg_left hprod hTnn
    _ = (9 / 10) * _ := mul_comm _ _

lemma sum_T_le (k : ℕ) : ∑ j ∈ Finset.Ico 14 k, T j ≤ 10 * T 14 := by
  have hgeom : ∀ n : ℕ, T (14 + n) ≤ (9 / 10 : ℚ) ^ n * T 14 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : T (14 + n + 1) ≤ (9 / 10 : ℚ) * T (14 + n) := T_step (by omega)
      calc T (14 + (n + 1)) = T (14 + n + 1) := by ring_nf
        _ ≤ (9 / 10) * T (14 + n) := hstep
        _ ≤ (9 / 10) * ((9 / 10) ^ n * T 14) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (9 / 10) ^ (n + 1) * T 14 := by ring
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (9 / 10 : ℚ) ^ i ≤ 10 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hrec : ∑ i ∈ Finset.range (n + 1), (9 / 10 : ℚ) ^ i =
          1 + (9 / 10) * ∑ i ∈ Finset.range n, (9 / 10 : ℚ) ^ i := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, pow_succ', ← Finset.mul_sum]
        ring
      linarith
  by_cases hk : k ≤ 14
  · rw [Finset.Ico_eq_empty (by omega)]
    simp [T_nonneg 14]
  · have hbij : ∑ j ∈ Finset.Ico 14 k, T j = ∑ i ∈ Finset.range (k - 14), T (14 + i) := by
      refine Finset.sum_bij (fun j _ => j - 14) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro i hi; rw [Finset.mem_range] at hi; exact ⟨14 + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj; congr 1; omega
    rw [hbij]
    calc ∑ i ∈ Finset.range (k - 14), T (14 + i)
        ≤ ∑ i ∈ Finset.range (k - 14), (9 / 10 : ℚ) ^ i * T 14 :=
          Finset.sum_le_sum fun i _ => hgeom i
      _ = (∑ i ∈ Finset.range (k - 14), (9 / 10 : ℚ) ^ i) * T 14 := by rw [← Finset.sum_mul]
      _ ≤ 10 * T 14 := mul_le_mul_of_nonneg_right (hsum (k - 14)) (T_nonneg 14)

lemma tail_induction (ps_hi : List ℕ)
    (hsort : ps_hi.Pairwise (· < ·))
    (hprime : ∀ p ∈ ps_hi, p.Prime ∧ 2 ^ 14 < p)
    {st₀ : ℚ × ℚ × ℚ} (hnn : nonneg3 st₀)
    (hb₀ : st₀.2.1 ≤ 836) (hs₀ : st₀.2.2 ≤ 813 / 1000) :
    ∀ k : ℕ, 14 ≤ k →
      let stk := (ps_hi.filter (fun p => decide (p ≤ 2 ^ k))).foldl F3 st₀
      nonneg3 stk ∧
      stk.2.1 ≤ 836 * ((k : ℚ) / 14) ^ 9 ∧
      stk.2.2 ≤ 813 / 1000 + ∑ j ∈ Finset.Ico 14 k, T j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hempty : ps_hi.filter (fun p => decide (p ≤ 2 ^ 14)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have := (hprime p hp).2
      simp; omega
    simp only [hempty, List.foldl_nil, Finset.Ico_self, Finset.sum_empty, add_zero]
    refine ⟨hnn, ?_, hs₀⟩
    norm_num; exact hb₀
  | succ k hk ih =>
    set ps_k := ps_hi.filter (fun p => decide (p ≤ 2 ^ k))
    set ps_k1 := ps_hi.filter (fun p => decide (p ≤ 2 ^ (k + 1)))
    set blk := ps_hi.filter (fun p => decide (2 ^ k < p ∧ p ≤ 2 ^ (k + 1)))
    have hsplit : ps_k1 = ps_k ++ blk := by
      have hps_k1_sort : ps_k1.Pairwise (· < ·) := hsort.filter _
      have hsp := split_pairwise_lt (2 ^ k) hps_k1_sort
      have h1 : ps_k1.filter (fun x => decide (x ≤ 2 ^ k)) = ps_k := by
        dsimp [ps_k1, ps_k]
        rw [List.filter_filter]
        congr 1; funext x
        have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        by_cases hx : x ≤ 2 ^ k
        · simp [hx, hx.trans hpow]
        · simp [hx]
      have h2 : ps_k1.filter (fun x => decide (2 ^ k < x)) = blk := by
        dsimp [ps_k1, blk]
        rw [List.filter_filter]
        congr 1; funext x
        by_cases ha : 2 ^ k < x <;> by_cases hb : x ≤ 2 ^ (k + 1) <;> simp [ha, hb]
      rw [h1, h2] at hsp
      exact hsp
    have hstk1 : ps_k1.foldl F3 st₀ = blk.foldl F3 (ps_k.foldl F3 st₀) := by
      rw [hsplit, List.foldl_append]
    rw [hstk1]
    have hblk_p : ∀ p ∈ blk, p.Prime ∧ 2 ^ k < p ∧ p ≤ 2 ^ (k + 1) := by
      intro p hp
      rw [List.mem_filter] at hp
      simp only [decide_eq_true_eq] at hp
      exact ⟨(hprime p hp.1).1, hp.2.1, hp.2.2⟩
    have hblk_nd : blk.Nodup := (hsort.filter _).imp (fun h => ne_of_lt h)
    have hkm : k * blk.length ≤ 2 * 2 ^ k := prime_block_count k blk hblk_nd hblk_p
    have hbf := block_fold_bound k hk blk (fun p hp => (hblk_p p hp).2.1) ih.1
    have hpow := block_pow_le hk hkm
    have hb_new : (blk.foldl F3 (ps_k.foldl F3 st₀)).2.1 ≤ 836 * (((k + 1 : ℕ) : ℚ) / 14) ^ 9 := by
      calc (blk.foldl F3 (ps_k.foldl F3 st₀)).2.1
          ≤ (ps_k.foldl F3 st₀).2.1 * (1 + 4001 / (1000 * (2 ^ k : ℚ))) ^ blk.length := hbf.1
        _ ≤ (836 * ((k : ℚ) / 14) ^ 9) * (((k : ℚ) + 1) / (k : ℚ)) ^ 9 :=
            mul_le_mul ih.2.1 hpow (by positivity) (by positivity)
        _ = 836 * (((k + 1 : ℕ) : ℚ) / 14) ^ 9 := by
            have hkpos : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
            push_cast
            field_simp
    have hsum_step : ∑ j ∈ Finset.Ico 14 (k + 1), T j = (∑ j ∈ Finset.Ico 14 k, T j) + T k := by
      rw [Finset.sum_Ico_succ_top hk]
    have hmQ : (blk.length : ℚ) ≤ 2 * (2 ^ k : ℚ) / (k : ℚ) := by
      have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
      rw [le_div_iff₀ hkpos]
      have : ((k * blk.length : ℕ) : ℚ) ≤ ((2 * 2 ^ k : ℕ) : ℚ) := by exact_mod_cast hkm
      push_cast at this
      linarith
    have hsnn : 0 ≤ (ps_k.foldl F3 st₀).2.1 := ih.1.2.1
    have hb_mid : (ps_k.foldl F3 st₀).2.1 * (1 + 4001 / (1000 * (2 ^ k : ℚ))) ^ blk.length ≤
        836 * (((k : ℚ) + 1) / 14) ^ 9 := by
      calc (ps_k.foldl F3 st₀).2.1 * (1 + 4001 / (1000 * (2 ^ k : ℚ))) ^ blk.length
          ≤ (836 * ((k : ℚ) / 14) ^ 9) * (((k : ℚ) + 1) / (k : ℚ)) ^ 9 :=
            mul_le_mul ih.2.1 hpow (by positivity) (by positivity)
        _ = 836 * (((k : ℚ) + 1) / 14) ^ 9 := by
            have hkpos : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
            field_simp
    have hblk_inc : (blk.length : ℚ) *
        (4 * ((ps_k.foldl F3 st₀).2.1 * (1 + 4001 / (1000 * (2 ^ k : ℚ))) ^ blk.length) /
          (3 * (2 ^ k : ℚ) ^ 2)) ≤ T k := by
      calc (blk.length : ℚ) *
            (4 * ((ps_k.foldl F3 st₀).2.1 * (1 + 4001 / (1000 * (2 ^ k : ℚ))) ^ blk.length) /
              (3 * (2 ^ k : ℚ) ^ 2))
          ≤ (2 * (2 ^ k : ℚ) / (k : ℚ)) *
            (4 * (836 * (((k : ℚ) + 1) / 14) ^ 9) / (3 * (2 ^ k : ℚ) ^ 2)) := by
            apply mul_le_mul hmQ _ (by positivity) (by positivity)
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith
        _ = T k := by
            unfold T
            have hXpos : (2 ^ k : ℚ) ≠ 0 := by positivity
            have hkpos : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
            field_simp
            ring
    refine ⟨foldl_F3_nonneg blk (fun p hp => (hblk_p p hp).1.two_le) ih.1, hb_new, ?_⟩
    rw [hsum_step]
    linarith [hbf.2, ih.2.2, hblk_inc]

lemma final_arith : (813 / 1000 : ℚ) + 10 * T 14 < 1 := by
  unfold T
  norm_num

theorem fold_lt_one (ps : List ℕ) (hsort : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) :
    (ps.foldl F3 (1, 1, 0)).2.2 < 1 := by
  set ps_lo := ps.filter (fun x => decide (x ≤ 2 ^ 14))
  set ps_hi := ps.filter (fun x => decide (2 ^ 14 < x))
  have hsplit : ps = ps_lo ++ ps_hi := split_pairwise_lt (2 ^ 14) hsort
  rw [hsplit, List.foldl_append]
  set sieve := (List.range' 0 (2 ^ 14)).filter isCandidate
  have hsieve_sort : sieve.Pairwise (· < ·) := by
    have hr : ∀ s n : ℕ, (List.range' s n).Pairwise (· < ·) := by
      intro s n
      induction n generalizing s with
      | zero => simp
      | succ n ih =>
        rw [List.range'_succ, List.pairwise_cons]
        refine ⟨fun x hx => ?_, ih (s + 1)⟩
        rw [List.mem_range'] at hx
        omega
    exact (hr 0 (2 ^ 14)).filter _
  have hlo_sort : ps_lo.Pairwise (· < ·) := hsort.filter _
  have hlo_sub : ps_lo.Sublist sieve := by
    apply sublist_of_pairwise_lt hlo_sort hsieve_sort
    intro p hpm
    rw [List.mem_filter] at hpm
    simp only [decide_eq_true_eq] at hpm
    have hpp := hp p hpm.1
    have hlt : p < 2 ^ 14 := by
      have hne : p ≠ 2 ^ 14 := by
        intro heq
        have h2 : 2 ∣ p := by rw [heq]; exact dvd_pow_self 2 (by omega)
        rcases hpp.1.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
      omega
    rw [List.mem_filter]
    refine ⟨?_, isCandidate_of_prime hpp.1 hpp.2⟩
    rw [List.mem_range']
    exact ⟨p, hlt, by omega⟩
  have hsieve_ge5 : ∀ q ∈ sieve, 5 ≤ q := fun q hq =>
    five_le_of_isCandidate (List.mem_filter.mp hq).2
  have hnn0 : nonneg3 (1, 1, 0) := by norm_num [nonneg3]
  have hle_sieve : le3 (ps_lo.foldl F3 (1, 1, 0)) (sieve.foldl F3 (1, 1, 0)) :=
    foldl_F3_mono_sublist hlo_sub (fun q hq => by have := hsieve_ge5 q hq; omega) hnn0 (le3_refl _)
  have h0_scale : le3 (1, 1, 0) (scale (1000000, 1000000, 0)) := by
    norm_num [le3, scale]
  have hsieve_hi : le3 (sieve.foldl F3 (1, 1, 0)) (scale (sieve.foldl F3_hi (1000000, 1000000, 0))) :=
    foldl_F3_le_hi sieve hsieve_ge5 h0_scale
  have hlo_hi : le3 (ps_lo.foldl F3 (1, 1, 0)) (scale (10119785, 835772937, 812898)) := by
    have heq : sieve.foldl F3_hi (1000000, 1000000, 0) = (10119785, 835772937, 812898) := by
      rw [← foldBlock_eq_foldl, foldBlock_14_eq]
    rw [heq] at hsieve_hi
    exact le3_trans hle_sieve hsieve_hi
  have hlo_nn : nonneg3 (ps_lo.foldl F3 (1, 1, 0)) :=
    foldl_F3_nonneg ps_lo (fun p hpm => by
      have := (hp p (List.mem_filter.mp hpm).1).2; omega) hnn0
  have hb0 : (ps_lo.foldl F3 (1, 1, 0)).2.1 ≤ 836 := by
    have : (ps_lo.foldl F3 (1, 1, 0)).2.1 ≤ (835772937 : ℚ) / 1000000 := hlo_hi.2.1
    linarith
  have hs0 : (ps_lo.foldl F3 (1, 1, 0)).2.2 ≤ 813 / 1000 := by
    have : (ps_lo.foldl F3 (1, 1, 0)).2.2 ≤ (812898 : ℚ) / 1000000 := hlo_hi.2.2
    linarith
  have hhi_sort : ps_hi.Pairwise (· < ·) := hsort.filter _
  have hhi_p : ∀ p ∈ ps_hi, p.Prime ∧ 2 ^ 14 < p := by
    intro p hpm
    rw [List.mem_filter] at hpm
    simp only [decide_eq_true_eq] at hpm
    exact ⟨(hp p hpm.1).1, hpm.2⟩
  set K := max 14 (ps_hi.foldl max 0)
  have hK14 : 14 ≤ K := le_max_left _ _
  have hall_le : ∀ p ∈ ps_hi, p ≤ 2 ^ K := by
    have hfold_max : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
      intro l
      induction l with
      | nil => intro a; exact ⟨le_rfl, fun _ h => by simp at h⟩
      | cons y ys ih =>
        intro a
        obtain ⟨h1, h2⟩ := ih (max a y)
        refine ⟨(le_max_left a y).trans h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact (le_max_right a x).trans h1
        · exact h2 x hxs
    intro p hpm
    have hp_le : p ≤ K := ((hfold_max ps_hi 0).2 p hpm).trans (le_max_right _ _)
    exact hp_le.trans (Nat.lt_two_pow_self.le)
  have hfilt_eq : ps_hi.filter (fun p => decide (p ≤ 2 ^ K)) = ps_hi := by
    rw [List.filter_eq_self]
    intro p hpm
    simp [hall_le p hpm]
  have ht := (tail_induction ps_hi hhi_sort hhi_p hlo_nn hb0 hs0 K hK14).2.2
  rw [hfilt_eq] at ht
  have hsum := sum_T_le K
  linarith [final_arith]

end E7Num

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R1_H1_R1.H2 := by
  intro D r hD
  apply E7H1.H1_proof D r hD
  set ps := (D.lcm id).primeFactors.sort (· ≤ ·)
  have hsort : ps.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p := by
    intro p hpm
    rw [Finset.mem_sort] at hpm
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hdvd_lcm : p ∣ D.lcm id := Nat.dvd_of_mem_primeFactors hpm
    have hdvd_prod : p ∣ ∏ d ∈ D, d :=
      hdvd_lcm.trans (Finset.lcm_dvd fun d hd => Finset.dvd_prod_of_mem (fun x => x) hd)
    obtain ⟨d, hd, hpd⟩ := (hprime.prime.dvd_finsetProd_iff (fun x => x)).mp hdvd_prod
    have hdd := hD d hd
    have hne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpd
      exact Nat.not_even_iff_odd.mpr hdd.2.1 (even_iff_two_dvd.mpr hpd)
    have hne3 : p ≠ 3 := by
      intro h3
      rw [h3] at hpd
      exact hdd.2.2 hpd
    have hne4 : p ≠ 4 := fun h4 => by
      rw [h4] at hprime
      exact (by decide : ¬ Nat.Prime 4) hprime
    have hge2 : 2 ≤ p := hprime.two_le
    exact ⟨hprime, by omega⟩
  exact E7Num.fold_lt_one ps hsort hp
