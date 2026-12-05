import OMAReductions.R_Erdos30_erdos_30_R2
import Mathlib

/-! Test gluing only on equal summands and on one balanced prime split per
large integer. Dyadic amplification controls the upper error; peeling off
prime summands controls the lower error by geometric contraction. -/

-- Reduction Erdos30.erdos_30.R2.H1.R3 of step Erdos30.erdos_30.R2.H1
-- Credit: @William7743

namespace OMA.R_Erdos30_erdos_30_R2_H1_R3

open Filter Erdos30

/-- Only glue two rulers of identical square length. -/
def H1 : Prop := ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ n ≥ K,
  2 * (h (n^2) : ℝ) ≤ h ((2*n)^2) + (n : ℝ)^δ

/-- One successful gluing with a prime in the middle third suffices at each scale. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ n ≥ K,
  ∃ p r : ℕ, n = p+r ∧ p.Prime ∧ n ≤ 3*p ∧ 3*p ≤ 2*n ∧
    (h (p^2) : ℝ) + h (r^2) ≤ h (n^2) + (n : ℝ)^δ

lemma dyadic_upper (hg : H1) {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1/2) :
    ∃ K : ℕ, ∀ n ≥ K, (h (n^2) : ℝ) ≤ n + 4*(n : ℝ)^δ := by
  obtain ⟨K,hK⟩ := hg δ hδ
  let F (n : ℕ) : ℝ := h (n^2) - (n : ℝ) - 4*(n : ℝ)^δ
  have hd : (2:ℝ)^δ ≤ 7/4 := calc
    (2:ℝ)^δ ≤ 2^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hhalf
    _ = Real.sqrt 2 := (Real.sqrt_eq_rpow _).symm
    _ ≤ 7/4 := by rw [Real.sqrt_le_iff]; norm_num
  have step (m : ℕ) (hm : K ≤ m) : 2*F m ≤ F (2*m) := by
    dsimp only [F]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]
    nlinarith [hK m hm, mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (Nat.cast_nonneg m) δ)]
  refine ⟨K, ?_⟩
  intro n hn
  by_contra! hbad
  have hf : 0 < F n := by dsimp [F]; linarith
  have amp (j : ℕ) : (2:ℝ)^j * F n ≤ F (2^j*n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
      have hm : K ≤ 2^j*n := hn.trans (by simpa using Nat.mul_le_mul_right n hj)
      have hh := step (2^j*n) hm
      rw [pow_succ, Nat.pow_succ, show 2^j*2*n = 2*(2^j*n) by ring]
      linarith
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((Real.sqrt n+1)/F n) (by norm_num : (1:ℝ)<2)
  let t : ℕ := 2^j
  have ht : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ (2:ℕ)^j from Nat.one_le_pow _ _ (by decide))
  have hbig : Real.sqrt n+1 < (t:ℝ)*F n := by
    simpa [t] using (div_lt_iff₀ hf).mp hj
  have ha := amp (j+j)
  rw [pow_add, Nat.pow_add] at ha
  change (2:ℝ)^j * 2^j * F n ≤ F (t*t*n) at ha
  have htcast : (2:ℝ)^j = t := by simp [t]
  rw [htcast] at ha
  have hu := OMA.R_Erdos30_erdos_30_R2.square_upper (t*t*n)
  have hs : Real.sqrt ((t*t*n : ℕ) : ℝ) = (t:ℝ)*Real.sqrt n := by
    push_cast
    rw [← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg t)]
  rw [hs] at hu
  have hnon := Real.rpow_nonneg (Nat.cast_nonneg (t*t*n)) δ
  dsimp only [F] at ha
  nlinarith [mul_lt_mul_of_pos_left hbig (by linarith : 0 < (t:ℝ))]

lemma prime_peeling (hg : H2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ h (n^2) + C*(n : ℝ)^δ := by
  obtain ⟨K,hK⟩ := hg δ hδ
  let ρ : ℝ := (2/3 : ℝ)^δ
  have hr : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  let A := 2/(1-ρ)
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hbudget : A*(1-ρ) = 2 := div_mul_cancel₀ _ (by linarith)
  have bound (n : ℕ) : (n : ℝ) ≤ h (n^2) + A*(n : ℝ)^δ + K := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ K
      · have hkn : (n : ℝ) ≤ K := by exact_mod_cast hn
        have hp := mul_nonneg ha (Real.rpow_nonneg (Nat.cast_nonneg n) δ)
        linarith [Nat.cast_nonneg (α := ℝ) (Erdos30.h (n^2))]
      obtain ⟨p,r,he,hp,hlo,hhi,hgl⟩ := hK n (by omega)
      have hir := ih r (by have := hp.pos; omega)
      have hprime := OMA.R_Erdos30_erdos_30_R2.prime_lower p hp
      have hre : (r : ℝ) ≤ (2/3 : ℝ)*n := by
        have h : (3:ℝ)*r ≤ 2*n := by exact_mod_cast (show 3*r ≤ 2*n by omega)
        linarith
      have hcon : (r : ℝ)^δ ≤ ρ*(n : ℝ)^δ := by
        have e := Real.rpow_le_rpow (Nat.cast_nonneg r) hre hδ.le
        simpa [ρ, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2/3) (Nat.cast_nonneg n)] using e
      have hn1 : (1 : ℝ) ≤ (n : ℝ)^δ := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) hδ.le
      have hnr : (n : ℝ) = p+r := by exact_mod_cast he
      nlinarith [mul_le_mul_of_nonneg_left hcon ha, congrArg (fun t : ℝ => t*(n : ℝ)^δ) hbudget]
  refine ⟨A+K, by positivity, ?_⟩
  intro n hn
  have hn1 := Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) hδ.le
  nlinarith [bound n, mul_le_mul_of_nonneg_left hn1 (Nat.cast_nonneg (α := ℝ) K)]

/-- Bertrand supplies a prime in the middle third; hence the sparse tests
are necessary for the parent gluing condition as well. -/
lemma tests_of_gluing (hg : OMA.R_Erdos30_erdos_30_R2.H1) : H1 ∧ H2 := by
  constructor
  · intro δ hδ
    obtain ⟨K,hK⟩ := hg δ hδ
    refine ⟨K,fun n hn => ?_⟩
    simpa [two_mul] using hK n n hn le_rfl (by omega)
  · intro δ hδ
    obtain ⟨K,hK⟩ := hg δ hδ
    refine ⟨3*(K+1),fun n hn => ?_⟩
    obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/3) (by omega)
    let r := n-p
    have he : n = p+r := by dsimp [r]; omega
    refine ⟨p,r,he,hp,by omega,by omega,?_⟩
    rcases le_total p r with hpr | hrp
    · have hh := hK p r (by omega) hpr (by omega)
      rw [← he] at hh
      linarith [Real.rpow_le_rpow (Nat.cast_nonneg p) (by exact_mod_cast (show p ≤ n by omega) : (p:ℝ) ≤ n) hδ.le]
    · have hh := hK r p (by omega) hrp (by omega)
      rw [Nat.add_comm r p, ← he] at hh
      linarith [Real.rpow_le_rpow (Nat.cast_nonneg r) (by exact_mod_cast (show r ≤ n by omega) : (r:ℝ) ≤ n) hδ.le]

lemma discrepancy : H1 → H2 → ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ a b : ℕ,
    K ≤ a → a ≤ b → b ≤ 2*a →
    |(h (a^2) : ℝ) + h (b^2) - h ((a+b)^2)| ≤ (a : ℝ)^δ := by
  intro hd hp δ hδ
  let θ : ℝ := min (δ/2) (1/2)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hgap : 0 < δ-θ := by have := min_le_left (δ/2) (1/2:ℝ); dsimp [θ]; linarith
  obtain ⟨K,hK⟩ := dyadic_upper hd hθ (min_le_right _ _)
  obtain ⟨C,hC,hL⟩ := prime_peeling hp hθ
  let B := max C 4
  let D : ℝ := B*(1+2^θ+3^θ)
  have lim : Tendsto (fun a : ℕ => (a : ℝ)^(δ-θ)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.mp (lim.eventually (eventually_ge_atTop D))
  refine ⟨max 1 (max M K), ?_⟩
  intro a b ha hab hba
  have h1 := hK a (by omega)
  have h2 := hK b (by omega)
  have h3 := hL (a+b) (by omega)
  have h4 := hK (a+b) (by omega)
  have h5 := hL a (by omega)
  have h6 := hL b (by omega)
  have compare (m k : ℕ) (hk : m ≤ k*a) : (m : ℝ)^θ ≤ (k : ℝ)^θ*(a : ℝ)^θ := by
    rw [← Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg a)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hk) hθ.le
  have hb := compare b 2 hba
  have hc := compare (a+b) 3 (by omega)
  have hallow : D*(a : ℝ)^θ ≤ (a : ℝ)^δ := by
    calc D*(a : ℝ)^θ ≤ (a : ℝ)^(δ-θ)*(a : ℝ)^θ :=
          mul_le_mul_of_nonneg_right (hM a (by omega)) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by exact_mod_cast (show 0 < a by omega)), sub_add_cancel]
  norm_num only [Nat.cast_ofNat] at hb hc
  push_cast at h3 h4 hc
  have hB : 0 ≤ B := le_trans hC (le_max_left _ _)
  have bounded (x : ℝ) (hx : 0 ≤ x) : C*x ≤ B*x ∧ 4*x ≤ B*x :=
    ⟨mul_le_mul_of_nonneg_right (le_max_left _ _) hx, mul_le_mul_of_nonneg_right (le_max_right _ _) hx⟩
  obtain ⟨haC,ha4⟩ := bounded _ (Real.rpow_nonneg (Nat.cast_nonneg a) θ)
  obtain ⟨hbC,hb4⟩ := bounded _ (Real.rpow_nonneg (Nat.cast_nonneg b) θ)
  obtain ⟨hcC,hc4⟩ := bounded _ (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ a+b) θ)
  have hsum : B*(a:ℝ)^θ + B*(b:ℝ)^θ + B*((a:ℝ)+b)^θ ≤ (a:ℝ)^δ := by
    dsimp only [D] at hallow
    nlinarith [mul_le_mul_of_nonneg_left hb hB, mul_le_mul_of_nonneg_left hc hB]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- In the parent reduction, the one-sided gluing condition already implies
the reverse comparison and hence the original Erdős estimate. -/
lemma gluing_iff_erdos30 :
    OMA.R_Erdos30_erdos_30_R2.H1 ↔ type_of% @Erdos30.erdos_30 := by
  constructor
  · intro hg
    obtain ⟨hd,hp⟩ := tests_of_gluing hg
    apply OMA.R_Erdos30_erdos_30_R2.main hg
    intro δ hδ
    obtain ⟨K,hK⟩ := discrepancy hd hp δ hδ
    exact ⟨K,fun a b ha hab hba => by linarith [(abs_le.mp (hK a b ha hab hba)).1]⟩
  · intro h
    exact (OMA.R_Erdos30_erdos_30_R2.comparisons_of_target h).1

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2.H1 := by
  intro hd hp δ hδ
  obtain ⟨K,hK⟩ := discrepancy hd hp δ hδ
  exact ⟨K,fun a b ha hab hba => by linarith [(abs_le.mp (hK a b ha hab hba)).2]⟩

end OMA.R_Erdos30_erdos_30_R2_H1_R3