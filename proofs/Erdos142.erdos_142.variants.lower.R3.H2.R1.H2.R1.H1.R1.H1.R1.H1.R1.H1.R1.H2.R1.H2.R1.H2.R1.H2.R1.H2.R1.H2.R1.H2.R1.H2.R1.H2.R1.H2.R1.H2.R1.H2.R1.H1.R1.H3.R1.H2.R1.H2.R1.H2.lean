import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib


/-! The large-modulus quadratic inverse step by the classical route (Gowers; Green and Tao, An inverse theorem for the
Gowers U^3(G) norm: symmetry argument and integration on a Bohr set). The parent turns local Bohr frequencies of the
derivatives f x * star (f (x+h)) into a chart of degree two. H1 is the analytic step: the local frequencies give a
correlation of f with a localised bracket-quadratic phase, that is a product of tent windows in the fractional parts
of m real linear forms tau i * x - gamma i, times e(Q), Q a real polynomial of degree at most two in x and in the
nearest integers of those forms. H2 is the algebraic step: such a localised bracket-quadratic phase is, up to four
shifts of the phase, a scalar chart of degree two with m slots of weight one and one slot of weight two. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

def H1 : Prop :=
 ∃ K : ℕ, 2 ≤ K ∧ ∀ (n : ℕ+) (y : ℝ) (f : ZMod n → ℂ) (S : Finset (ZMod n)) (r : ℕ) (t c b : Fin r → ℝ) (a : ℝ) (u : ZMod n),
 2 ≤ y → exp ((y+K)^K) ≤ (n:ℝ) → (∀ x, ‖f x‖ ≤ 1) → exp (-y)*n ≤ #S → (r:ℝ) ≤ y →
 (∀ i, t i ∈ Ico 0 1 ∧ (∃ z : ℤ, (n:ℝ)*t i=z) ∧ |c i| ≤ exp y) →
 (∀ h ∈ S, let l i := (AddCircle.equivIco 1 (-(1/2)) ((((h.val:ℝ)-u.val)*t i-c i : ℝ) : UnitAddCircle)).val
 (∀ i, |l i| ≤ 1/16) ∧ exp (-y) ≤ ‖𝔼 x, f x*star (f (x+h))*star (AddCircle.toCircle
 ((x.val*(a+∑ i, l i*b i) : ℝ) : UnitAddCircle) : ℂ)‖) →
 ∃ (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β : ℝ), (m:ℝ) ≤ (y+K)^K ∧
 exp (-(y+K)^K) ≤ ‖𝔼 x : ZMod n, f x*star (((∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|) : ℝ) : ℂ)*Complex.exp ((2*π*(α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j)) : ℝ)*Complex.I))‖

def H2 : Prop :=
 let A (n : ℕ+) (s : ℕ) (y : ℝ) (g : ZMod n → ℂ) := ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
 (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
 (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧
 ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 ∀ (n : ℕ+) (y : ℝ) (f : ZMod n → ℂ) (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β : ℝ), (m:ℝ) ≤ y →
 exp (-y) ≤ ‖𝔼 x : ZMod n, f x*star (((∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|) : ℝ) : ℂ)*Complex.exp ((2*π*(α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j)) : ℝ)*Complex.I))‖ →
 ∃ g, A n 2 (9*y+9) g ∧ exp (-(9*y+9)) ≤ ‖𝔼 x, f x*star (g x)‖

theorem pow_add_le {x : ℝ} (hx : 1 ≤ x) {b : ℝ} (hb : 0 ≤ b) (a : ℕ) (ha : 1 ≤ a) :
    x ^ a + b ≤ (x + b) ^ a := by
  obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have h1 : x ^ a ≤ (x + b) ^ a := pow_le_pow_left₀ (by linarith) (by linarith) a
  have h2 : (1 : ℝ) ≤ x ^ a := one_le_pow₀ hx
  rw [pow_succ, pow_succ]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (by linarith : (0:ℝ) ≤ x) hb)]

theorem budget2 {p : ℝ} (hp : 2 ≤ p) (a c : ℕ) (ha : 2 ≤ a) (hc : 2 ≤ c) :
    ((p + a) ^ a + c) ^ c ≤ (p + (a + c + a * c : ℕ)) ^ (a + c + a * c) := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have h1 : (p + a) ^ a + c ≤ (p + a + c) ^ a := pow_add_le (by linarith) (by linarith) a (by omega)
  have h2 : ((p + a) ^ a + c) ^ c ≤ (p + a + c) ^ (a * c) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 c
  have h3 : (p + a + c) ^ (a * c) ≤ (p + (a + c + a * c : ℕ)) ^ (a * c) := by
    apply pow_le_pow_left₀ (by linarith)
    push_cast
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a) (by linarith : (0:ℝ) ≤ c)]
  have h4 : (p + (a + c + a * c : ℕ)) ^ (a * c) ≤ (p + (a + c + a * c : ℕ)) ^ (a + c + a * c) :=
    pow_le_pow_right₀ (by push_cast; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a) (by linarith : (0:ℝ) ≤ c)]) (by omega)
  linarith



theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro ha hb
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2
  intro A lf
  obtain ⟨k0, hk0, hlf⟩ := lf
  obtain ⟨K, hK, hA⟩ := ha
  have hm1 : 2 ≤ k0 + K + k0 * K := by
    have := Nat.zero_le (k0 * K)
    omega
  refine ⟨(k0 + K + k0 * K) + 9 + (k0 + K + k0 * K) * 9, by omega, ?_⟩
  intro n p hp f hf d m y hn hm
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have hk0' : (2 : ℝ) ≤ k0 := by exact_mod_cast hk0
  have hm8 : exp (-p) ^ 8 ≤ m.re := hm
  obtain ⟨S, hS, r, t, c, b, a, u, hr, htc, hcorr⟩ := hlf n p hp0 f hf hm8
  have hy0 : (2 : ℝ) ≤ (p + k0) ^ k0 := by
    have h1 : p + k0 ≤ (p + k0) ^ k0 := le_self_pow₀ (by linarith) (by omega)
    linarith
  have b1 : ((p + k0) ^ k0 + K) ^ K ≤
      (p + (k0 + K + k0 * K : ℕ)) ^ (k0 + K + k0 * K) := budget2 hp k0 K hk0 hK
  have hy1 : (0 : ℝ) ≤ ((p + k0) ^ k0 + K) ^ K := by positivity
  have b2 : (((p + k0) ^ k0 + K) ^ K + (9 : ℕ)) ^ 9 ≤
      (p + ((k0 + K + k0 * K) + 9 + (k0 + K + k0 * K) * 9 : ℕ)) ^
        ((k0 + K + k0 * K) + 9 + (k0 + K + k0 * K) * 9) := by
    have h : ((p + k0) ^ k0 + K) ^ K + (9 : ℕ) ≤
        (p + (k0 + K + k0 * K : ℕ)) ^ (k0 + K + k0 * K) + (9 : ℕ) := by linarith
    refine le_trans (pow_le_pow_left₀ (by positivity) h 9) ?_
    exact budget2 hp (k0 + K + k0 * K) 9 hm1 (by norm_num)
  have b3 : 9 * ((p + k0) ^ k0 + K) ^ K + 9 ≤ (((p + k0) ^ k0 + K) ^ K + (9 : ℕ)) ^ 9 := by
    have h9 : ((9 : ℕ) : ℝ) = 9 := by norm_num
    rw [h9]
    have hs : (9 : ℝ) ≤ ((p + k0) ^ k0 + K) ^ K + 9 := by linarith
    have h2 : (((p + k0) ^ k0 + K) ^ K + 9) ^ 2 ≤ (((p + k0) ^ k0 + K) ^ K + 9) ^ 9 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hcost := b3.trans b2
  have hn1 : exp (((p + k0) ^ k0 + K) ^ K) ≤ (n : ℝ) :=
    le_trans (exp_le_exp.mpr (by linarith)) hn
  obtain ⟨mm, τ, γ, μ, ν, κ, α, β, hmm, hΨ⟩ :=
    hA n ((p + k0) ^ k0) f S r t c b a u hy0 hn1 hf hS hr htc hcorr
  obtain ⟨g, hg, hgc⟩ := hb n (((p + k0) ^ k0 + K) ^ K) f mm τ γ μ ν κ α β hmm hΨ
  refine ⟨g, ?_, le_trans (exp_le_exp.mpr (neg_le_neg hcost)) hgc⟩
  obtain ⟨dd, w, P, bφ, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg
  exact ⟨dd, w, P, bφ, L, h1, h2, h3, h4, h5, h6, h7.trans hcost, h8⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

namespace Child1

/- Symmetry argument and integration of the U^3 inverse theorem (Gowers; Green and Tao, An inverse theorem for the Gowers
U^3(G) norm), in a short form: two Cauchy-Schwarz steps give many d for which the antisymmetric form omega(p,d) is close to
an integer for all small p; then x = x0 + p, z = z0 + 2 d and one Fourier step give the correlation. Only Mathlib is used. -/
namespace OMAU3
open Real Finset
open scoped BigOperators

noncomputable def ee (x : ℝ) : ℂ := Complex.exp (((2*π*x : ℝ) : ℂ) * Complex.I)

theorem ee_add (x y : ℝ) : ee (x+y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem ee_zero : ee 0 = 1 := by simp [ee]
theorem ee_norm (x : ℝ) : ‖ee x‖ = 1 := by unfold ee; exact Complex.norm_exp_ofReal_mul_I _
theorem ee_star (x : ℝ) : star (ee x) = ee (-x) := by
  unfold ee
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- a large sum has a large term among the good indices -/
theorem exists_good (R : G → ℂ) (Gd : Finset G) (M k : ℝ) (hM : 0 < M) (hk : 0 < k)
    (hR : ∀ s, ‖R s‖ ≤ M) (hbad : (#(univ \ Gd) : ℝ) ≤ k/4 * Fintype.card G)
    (hS : k * M * Fintype.card G ≤ ‖∑ s, R s‖) : ∃ s ∈ Gd, k/2*M ≤ ‖R s‖ := by
  by_contra hc
  push Not at hc
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 : ‖∑ s, R s‖ ≤ ∑ s, ‖R s‖ := norm_sum_le _ _
  have h2 : ∑ s, ‖R s‖ = ∑ s ∈ univ \ Gd, ‖R s‖ + ∑ s ∈ Gd, ‖R s‖ :=
    (sum_sdiff (subset_univ Gd)).symm
  have h3 : ∑ s ∈ univ \ Gd, ‖R s‖ ≤ #(univ \ Gd) * M := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ (fun s _ => hR s)
  have h4 : ∑ s ∈ Gd, ‖R s‖ ≤ #Gd * (k/2*M) := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ (fun s hs => (hc s hs).le)
  have h5 : (#Gd : ℝ) ≤ Fintype.card G := by exact_mod_cast card_le_univ Gd
  have h6 : (#Gd : ℝ) * (k/2*M) ≤ Fintype.card G * (k/2*M) := by gcongr
  have h7 : (#(univ \ Gd) : ℝ) * M ≤ k/4 * Fintype.card G * M := by gcongr
  have : 0 < k * M * Fintype.card G := by positivity
  nlinarith

theorem exists_avg (R : G → ℝ) (k : ℝ) (hS : k * Fintype.card G ≤ ∑ s, R s) : ∃ s, k ≤ R s := by
  by_contra hc
  push Not at hc
  have : ∑ s, R s < ∑ _s : G, k := sum_lt_sum_of_nonempty univ_nonempty (fun s _ => hc s)
  rw [sum_const, card_univ, nsmul_eq_mul] at this
  linarith

structure Loc (ν P L : G → ℝ) : Prop where
  nn : ∀ p, 0 ≤ ν p
  sub : ∀ p q, ν (p-q) ≤ ν p + ν q
  add : ∀ p q, ν (p+q) ≤ ν p + ν q
  Padd : ∀ p q, ν p + ν q < 1/2 → P (p+q) = P p + P q
  Psub : ∀ p q, ν p + ν q < 1/2 → P (p-q) = P p - P q
  Ladd : ∀ p q, ν p + ν q < 1/2 → L (p+q) = L p + L q
  Lsub : ∀ p q, ν p + ν q < 1/2 → L (p-q) = L p - L q

noncomputable def vv (ν : G → ℝ) (N : ℝ) (q : G) : ℝ := max 0 (1 - N * ν q)

theorem vv_nn (ν : G → ℝ) (N : ℝ) (q : G) : 0 ≤ vv ν N q := le_max_left _ _
theorem vv_le {ν : G → ℝ} {N : ℝ} (hN : 0 ≤ N) (hν : ∀ p, 0 ≤ ν p) (q : G) : vv ν N q ≤ 1 := by
  unfold vv; refine max_le (by norm_num) ?_
  have := mul_nonneg hN (hν q); linarith
theorem vv_supp {ν : G → ℝ} {N : ℝ} (hN : 0 < N) {q : G} (h : vv ν N q ≠ 0) : ν q < 1/N := by
  by_contra hc
  push Not at hc
  apply h
  unfold vv
  refine max_eq_left ?_
  rw [div_le_iff₀ hN] at hc; linarith
theorem vv_lip {ν P L : G → ℝ} (h : Loc ν P L) {N : ℝ} (hN : 0 ≤ N) (q p : G) : |vv ν N q - vv ν N (q-p)| ≤ N * ν p := by
  unfold vv
  have h1 := mul_le_mul_of_nonneg_left (h.sub q p) hN
  have h2 := h.add (q-p) p
  rw [sub_add_cancel] at h2
  have h2 := mul_le_mul_of_nonneg_left h2 hN
  have h3 := mul_nonneg hN (h.nn p)
  rw [abs_le]
  rcases max_cases 0 (1 - N * ν q) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases max_cases 0 (1 - N * ν (q-p)) with ⟨b, _⟩ | ⟨b, _⟩ <;>
    rw [a, b] <;> constructor <;> linarith

/-- two Cauchy-Schwarz steps and a shift: many `d` for which `P p * L d - P d * L p` is almost an integer for all small `p` -/
theorem sym {ν P L : G → ℝ} (h : Loc ν P L) {N : ℝ} (hN : 32 ≤ N) (A B : G → ℂ) (hA : ∀ x, ‖A x‖ ≤ 1) (hB : ∀ x, ‖B x‖ ≤ 1)
    (V c : ℝ) (hV : V = ∑ q, vv ν N q) (hV0 : 0 < V) (hc : 0 < c)
    (hS : c * V^2 ≤ ‖∑ q, ∑ q', (vv ν N q : ℂ) * vv ν N q' * A q * B q' * ee (P q * L q' - P q' * L q)‖) :
    ∃ D : Finset G, (∀ d ∈ D, ν d ≤ 2/N) ∧ c^2/2 * V ≤ #D ∧
      ∀ d ∈ D, ∀ p, ν p ≤ 1/32 → ‖1 - ee (P p * L d - P d * L p)‖ * (c^2/2*V) ≤ Fintype.card G * (N * ν p) := by
  have hN0 : (0:ℝ) < N := by linarith
  have hN1 : 1/N ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) hN
  set v := vv ν N with hv
  have v0 : ∀ q, 0 ≤ v q := vv_nn ν N
  have v1 : ∀ q, v q ≤ 1 := vv_le hN0.le h.nn
  have vs : ∀ q, v q ≠ 0 → ν q < 1/N := fun q hq => vv_supp hN0 hq
  let I : G → ℂ := fun q => ∑ q', (v q' : ℂ) * B q' * ee (P q * L q' - P q' * L q)
  have nv : ∀ q, ‖(v q : ℂ)‖ = v q := fun q => by rw [Complex.norm_real, Real.norm_of_nonneg (v0 q)]
  have s1 : c * V^2 ≤ ∑ q, v q * ‖I q‖ := by
    refine hS.trans ((norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_))
    have : ∑ q', (v q : ℂ) * v q' * A q * B q' * ee (P q * L q' - P q' * L q) = (v q : ℂ) * A q * I q := by
      simp only [I, mul_sum]; exact sum_congr rfl fun q' _ => by ring
    rw [this, norm_mul, norm_mul, nv]
    exact mul_le_mul_of_nonneg_right (by nlinarith [v0 q, hA q]) (norm_nonneg _)
  have s2 : (∑ q, v q * ‖I q‖)^2 ≤ V * ∑ q, v q * ‖I q‖^2 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun q => √(v q)) (fun q => √(v q) * ‖I q‖)
    simp only [← mul_assoc, Real.mul_self_sqrt (v0 _), mul_pow, Real.sq_sqrt (v0 _)] at this
    rw [hV]; exact this
  have s3 : c^2 * V^3 ≤ ∑ q, v q * ‖I q‖^2 := by
    have : (c*V^2)^2 ≤ V * ∑ q, v q * ‖I q‖^2 := (pow_le_pow_left₀ (by positivity) s1 2).trans s2
    have : V * (c^2*V^3) ≤ V * ∑ q, v q * ‖I q‖^2 := by nlinarith
    exact le_of_mul_le_mul_left this hV0
  let J : G → ℂ := fun d => ∑ q, (v q : ℂ) * ee (P q * L d - P d * L q)
  have Jle : ∀ d, ‖J d‖ ≤ V := by
    intro d
    rw [hV]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
    rw [norm_mul, nv, ee_norm, mul_one]
  have s4 : ((∑ q, v q * ‖I q‖^2 : ℝ) : ℂ) = ∑ q'', ∑ q', (v q' : ℂ) * v q'' * B q' * star (B q'') * J (q' - q'') := by
    have : ∀ q, ((v q * ‖I q‖^2 : ℝ) : ℂ) = ∑ q'', ∑ q', (v q' : ℂ) * v q'' * B q' * star (B q'') * ((v q : ℂ) * ee (P q * L (q'-q'') - P (q'-q'') * L q)) := by
      intro q
      have e : ((v q * ‖I q‖^2 : ℝ) : ℂ) = (v q : ℂ) * (I q * star (I q)) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [e]
      simp only [I]
      rw [star_sum, sum_mul_sum, sum_comm, mul_sum]
      refine sum_congr rfl fun q'' _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun q' _ => ?_
      by_cases h1 : v q' = 0
      · simp [h1]
      by_cases h2 : v q'' = 0
      · simp [h2]
      have hs : ν q' + ν q'' < 1/2 := by have := vs _ h1; have := vs _ h2; linarith
      rw [h.Psub _ _ hs, h.Lsub _ _ hs, star_mul', star_mul', ee_star]
      have : P q * (L q' - L q'') - (P q' - P q'') * L q = (P q * L q' - P q' * L q) + -(P q * L q'' - P q'' * L q) := by ring
      rw [this, ee_add, Complex.star_def, Complex.conj_ofReal]; ring
    rw [Complex.ofReal_sum]
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun q'' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q' _ => ?_
    rw [← mul_sum]
  have s5 : c^2 * V^3 ≤ ∑ q'', v q'' * ∑ q', v q' * ‖J (q'-q'')‖ := by
    have : ∑ q, v q * ‖I q‖^2 ≤ ‖((∑ q, v q * ‖I q‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real]; exact le_abs_self _
    refine s3.trans (this.trans ?_)
    rw [s4]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q'' _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q' _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, nv, nv, norm_star]
    have a1 := hB q'
    have a2 := hB q''
    have : v q' * v q'' * ‖B q'‖ * ‖B q''‖ ≤ v q' * v q'' * 1 * 1 := by
      have := v0 q'
      have := v0 q''
      gcongr
    calc _ ≤ v q' * v q'' * 1 * 1 * ‖J (q'-q'')‖ := by gcongr
      _ = _ := by ring
  obtain ⟨q0, hq0, hq⟩ : ∃ q0, v q0 ≠ 0 ∧ c^2 * V^2 ≤ ∑ q', v q' * ‖J (q'-q0)‖ := by
    by_contra hcon
    push Not at hcon
    have : ∑ q'', v q'' * ∑ q', v q' * ‖J (q'-q'')‖ < ∑ q'', v q'' * (c^2*V^2) := by
      obtain ⟨q1, hq1⟩ : ∃ q, v q ≠ 0 := by
        by_contra hz; push Not at hz
        rw [hV] at hV0; simp [hz] at hV0
      refine sum_lt_sum (fun q _ => ?_) ⟨q1, mem_univ _, ?_⟩
      · by_cases hq : v q = 0
        · simp [hq]
        · exact mul_le_mul_of_nonneg_left (hcon q hq).le (v0 q)
      · exact mul_lt_mul_of_pos_left (hcon q1 hq1) (lt_of_le_of_ne (v0 q1) (Ne.symm hq1))
    rw [← sum_mul, ← hV] at this
    nlinarith
  let D := (univ : Finset G).filter (fun d => v (d+q0) ≠ 0 ∧ c^2/2*V ≤ ‖J d‖)
  have Dν : ∀ d ∈ D, ν d ≤ 2/N := by
    intro d hd
    have hd' := (mem_filter.mp hd).2.1
    have h1 := vs _ hd'
    have h2 := vs _ hq0
    have h3 := h.sub (d+q0) q0
    rw [add_sub_cancel_right] at h3
    have : 2/N = 1/N + 1/N := by ring
    linarith
  refine ⟨D, Dν, ?_, ?_⟩
  · have e1 : ∑ q', v q' * ‖J (q'-q0)‖ = ∑ d, v (d+q0) * ‖J d‖ :=
      (Fintype.sum_equiv (Equiv.addRight q0) _ _ (fun d => by simp)).symm
    rw [e1] at hq
    have e2 : ∀ d, v (d+q0) * ‖J d‖ ≤ (if d ∈ D then V else 0) + v (d+q0) * (c^2/2*V) := by
      intro d
      have i1 := v0 (d+q0)
      have i2 := v1 (d+q0)
      have i3 := Jle d
      have i4 := norm_nonneg (J d)
      split_ifs with hd
      · have : v (d+q0) * ‖J d‖ ≤ 1 * V := by gcongr
        have : 0 ≤ v (d+q0) * (c^2/2*V) := by positivity
        linarith
      · by_cases hz : v (d+q0) = 0
        · simp [hz]
        · have : ‖J d‖ < c^2/2*V := by
            by_contra hcc; push Not at hcc
            exact hd (mem_filter.mpr ⟨mem_univ _, hz, hcc⟩)
          rw [zero_add]; gcongr
    have e3 : ∑ d, v (d+q0) = V := by
      rw [hV]; exact Fintype.sum_equiv (Equiv.addRight q0) _ _ (fun d => by simp)
    have e4 := hq.trans (sum_le_sum fun d _ => e2 d)
    rw [sum_add_distrib, ← sum_mul, e3, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at e4
    have : V * (c^2/2*V) ≤ V * #D := by nlinarith
    exact le_of_mul_le_mul_left this hV0
  · intro d hd p hp
    have hJ := (mem_filter.mp hd).2.2
    have hdν := Dν d hd
    have key : (1 - ee (P p * L d - P d * L p)) * J d = ∑ q, ((v q - v (q-p) : ℝ) : ℂ) * ee (P q * L d - P d * L q) := by
      have e1 : ee (P p * L d - P d * L p) * J d = ∑ q, (v (q-p) : ℂ) * ee (P q * L d - P d * L q) := by
        have : ∑ q, (v (q-p) : ℂ) * ee (P q * L d - P d * L q) = ∑ q, (v q : ℂ) * ee (P (q+p) * L d - P d * L (q+p)) :=
          (Fintype.sum_equiv (Equiv.addRight p) _ _ (fun d => by simp)).symm
        rw [this]
        simp only [J, mul_sum]
        refine sum_congr rfl fun q _ => ?_
        by_cases h1 : v q = 0
        · simp [h1]
        have hs : ν q + ν p < 1/2 := by have := vs _ h1; linarith
        rw [h.Padd _ _ hs, h.Ladd _ _ hs]
        have : (P q + P p) * L d - P d * (L q + L p) = (P p * L d - P d * L p) + (P q * L d - P d * L q) := by ring
        rw [this, ee_add]; ring
      rw [sub_mul, one_mul, e1]
      simp only [J]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun q _ => ?_
      push_cast; ring
    calc _ ≤ ‖1 - ee (P p * L d - P d * L p)‖ * ‖J d‖ := by gcongr
      _ = ‖∑ q, ((v q - v (q-p) : ℝ) : ℂ) * ee (P q * L d - P d * L q)‖ := by rw [← norm_mul, key]
      _ ≤ ∑ q : G, N * ν p := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
        rw [norm_mul, ee_norm, mul_one, Complex.norm_real]
        exact vv_lip h hN0.le q p
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
theorem norm_char (ψ : AddChar G ℂ) (x : G) : ‖ψ x‖ = 1 := AddChar.norm_apply ψ x

theorem pars (a : G → ℂ) (ha : ∀ x, ‖a x‖ ≤ 1) :
    ∑ ψ : AddChar G ℂ, ‖∑ q, a q * ψ q‖^2 ≤ (Fintype.card G : ℝ)^2 := by
  have e : (∑ ψ : AddChar G ℂ, ((‖∑ q, a q * ψ q‖^2 : ℝ) : ℂ)) = ∑ q, (Fintype.card G : ℂ) * (a q * star (a q)) := by
    have e1 : ∀ ψ : AddChar G ℂ, ((‖∑ q, a q * ψ q‖^2 : ℝ) : ℂ) = ∑ q, ∑ q', a q * star (a q') * ψ (q - q') := by
      intro ψ
      have : ((‖∑ q, a q * ψ q‖^2 : ℝ) : ℂ) = (∑ q, a q * ψ q) * star (∑ q, a q * ψ q) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [this, star_sum, sum_mul_sum]
      refine sum_congr rfl fun q _ => sum_congr rfl fun q' _ => ?_
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, star_mul', Complex.star_def]
      ring
    simp_rw [e1]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    simp_rw [← mul_sum, AddChar.sum_apply_eq_ite]
    simp [sub_eq_zero]
    ring
  have e2 : ∑ ψ : AddChar G ℂ, ‖∑ q, a q * ψ q‖^2 = ∑ q, (Fintype.card G : ℝ) * ‖a q‖^2 := by
    have h3 : ∀ q, (Fintype.card G : ℂ) * (a q * star (a q)) = (((Fintype.card G : ℝ) * ‖a q‖^2 : ℝ) : ℂ) := by
      intro q
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    simp_rw [h3] at e
    exact_mod_cast e
  rw [e2]
  calc ∑ q, (Fintype.card G : ℝ) * ‖a q‖^2 ≤ ∑ q : G, (Fintype.card G : ℝ) * 1 := by
        gcongr with q; exact pow_le_one₀ (norm_nonneg _) (ha q)
    _ = _ := by simp; ring

/-- Fourier: a trilinear sum is controlled by one character sum -/
theorem fourier (F : G → ℂ) (g : G → ℂ) (H : G → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (hH : ∀ x, ‖H x‖ ≤ 1) (T : ℝ)
    (hT : T * Fintype.card G ≤ ‖∑ p, ∑ q, F p * g q * H (q-p)‖) :
    ∃ ψ : AddChar G ℂ, T ≤ ‖∑ p, F p * ψ p‖ := by
  by_contra hc
  push Not at hc
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have inv : ∀ x, (Fintype.card G : ℂ) * H x = ∑ ψ : AddChar G ℂ, (∑ s, H s * ψ s) * ψ (-x) := by
    intro x
    simp_rw [sum_mul]
    rw [sum_comm]
    have : ∀ s, ∑ ψ : AddChar G ℂ, H s * ψ s * ψ (-x) = H s * ∑ ψ : AddChar G ℂ, ψ (s - x) := by
      intro s; rw [mul_sum]; refine sum_congr rfl fun ψ _ => ?_
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
    simp_rw [this, AddChar.sum_apply_eq_ite]
    simp [sub_eq_zero]; ring
  have id1 : (Fintype.card G : ℂ) * ∑ p, ∑ q, F p * g q * H (q-p) =
     ∑ ψ : AddChar G ℂ, (∑ p, F p * ψ p) * ((∑ q, g q * ψ (-q)) * (∑ s, H s * ψ s)) := by
    have : ∀ p q, (Fintype.card G : ℂ) * (F p * g q * H (q-p)) =
       ∑ ψ : AddChar G ℂ, (F p * ψ p) * (g q * ψ (-q)) * (∑ s, H s * ψ s) := by
      intro p q
      have h := inv (q-p)
      calc _ = F p * g q * ((Fintype.card G : ℂ) * H (q-p)) := by ring
        _ = _ := by
          rw [h, mul_sum]
          refine sum_congr rfl fun ψ _ => ?_
          rw [neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
    simp_rw [mul_sum, this]
    simp_rw [← mul_sum]
    rw [sum_congr rfl (fun p _ => sum_comm), sum_comm]
    refine sum_congr rfl fun ψ _ => ?_
    simp_rw [← sum_mul, ← mul_sum]
    rw [← sum_mul]; ring
  have parsg : ∑ ψ : AddChar G ℂ, ‖∑ q, g q * ψ (-q)‖^2 ≤ (Fintype.card G : ℝ)^2 := by
    have := pars (fun x => g (-x)) (fun x => hg _)
    refine le_trans (le_of_eq (sum_congr rfl fun ψ _ => ?_)) this
    congr 2
    exact Fintype.sum_equiv (Equiv.neg G) _ _ (fun x => by simp)
  have parsH := pars H hH
  have cs : (∑ ψ : AddChar G ℂ, ‖∑ q, g q * ψ (-q)‖ * ‖∑ s, H s * ψ s‖) ≤ (Fintype.card G : ℝ)^2 := by
    have h1 : ∀ ψ : AddChar G ℂ, ‖∑ q, g q * ψ (-q)‖ * ‖∑ s, H s * ψ s‖ ≤
      (‖∑ q, g q * ψ (-q)‖^2 + ‖∑ s, H s * ψ s‖^2)/2 := fun ψ => by
        nlinarith [sq_nonneg (‖∑ q, g q * ψ (-q)‖ - ‖∑ s, H s * ψ s‖)]
    calc _ ≤ ∑ ψ : AddChar G ℂ, (‖∑ q, g q * ψ (-q)‖^2 + ‖∑ s, H s * ψ s‖^2)/2 := sum_le_sum fun ψ _ => h1 ψ
      _ = ((∑ ψ : AddChar G ℂ, ‖∑ q, g q * ψ (-q)‖^2) + ∑ ψ : AddChar G ℂ, ‖∑ s, H s * ψ s‖^2)/2 := by
        rw [← sum_div, sum_add_distrib]
      _ ≤ _ := by linarith
  obtain ⟨M, hM0, hM1, hM2⟩ : ∃ M : ℝ, 0 ≤ M ∧ M < T ∧ ∀ ψ : AddChar G ℂ, ‖∑ p, F p * ψ p‖ ≤ M := by
    obtain ⟨ψ0, _, h0⟩ := exists_max_image (univ : Finset (AddChar G ℂ)) (fun ψ => ‖∑ p, F p * ψ p‖) ⟨0, mem_univ _⟩
    exact ⟨_, norm_nonneg _, hc ψ0, fun ψ => h0 ψ (mem_univ _)⟩
  have b : (Fintype.card G : ℝ) * ‖∑ p, ∑ q, F p * g q * H (q-p)‖ ≤ M * (Fintype.card G : ℝ)^2 := by
    have : (Fintype.card G : ℝ) * ‖∑ p, ∑ q, F p * g q * H (q-p)‖ = ‖(Fintype.card G : ℂ) * ∑ p, ∑ q, F p * g q * H (q-p)‖ := by
      rw [norm_mul]; simp
    rw [this, id1]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ ψ : AddChar G ℂ, M * (‖∑ q, g q * ψ (-q)‖ * ‖∑ s, H s * ψ s‖) := by
          refine sum_le_sum fun ψ _ => ?_
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right (hM2 ψ) (by positivity)
      _ ≤ _ := by rw [← mul_sum]; gcongr
  have : T * (Fintype.card G:ℝ)^2 ≤ M * (Fintype.card G:ℝ)^2 := by nlinarith
  have := le_of_mul_le_mul_right this (by positivity)
  linarith

/-- first use: Cauchy-Schwarz in `x` removes `f`, then `x = s + q + q'` -/
theorem first {ν P L : G → ℝ} (h : Loc ν P L) {N : ℝ} (hN : 32 ≤ N) (f f2 C : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hf2 : ∀ x, ‖f2 x‖ ≤ 1) (hC : ∀ x, ‖C x‖ ≤ 1) (ξ val : G → ℝ) (Gd : Finset G) (η k : ℝ) (hk : 0 < k)
    (hξ : ∀ a w, C (a-w) ≠ 0 → ν w ≤ 1/8 → ξ (a-w) = ξ a - L w)
    (hval : ∀ s ∈ Gd, ∀ w, ν w ≤ η → val (s+w) = val s + P w) (hη : 2/N ≤ η)
    (hS : k * (Fintype.card G : ℝ)^2 ≤ ‖∑ x, ∑ z, f x * (f2 z * C (z-x) * ee (-(val x * ξ (z-x))))‖)
    (hbad : (#(univ \ Gd) : ℝ) ≤ k^2/4 * Fintype.card G)
    (V : ℝ) (hV : V = ∑ q, vv ν N q) (hV0 : 0 < V) :
    ∃ A B : G → ℂ, (∀ x, ‖A x‖ ≤ 1) ∧ (∀ x, ‖B x‖ ≤ 1) ∧
      k^2/2 * V^2 ≤ ‖∑ q, ∑ q', (vv ν N q : ℂ) * vv ν N q' * A q * B q' * ee (P q * L q' - P q' * L q)‖ := by
  have hN0 : (0:ℝ) < N := by linarith
  have hN1 : 1/N ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) hN
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set v := vv ν N with hv
  have v0 : ∀ q, 0 ≤ v q := vv_nn ν N
  have vs : ∀ q, v q ≠ 0 → ν q < 1/N := fun q hq => vv_supp hN0 hq
  have nv : ∀ q, ‖(v q : ℂ)‖ = v q := fun q => by rw [Complex.norm_real, Real.norm_of_nonneg (v0 q)]
  let φ : G → G → ℂ := fun x z => f2 z * C (z-x) * ee (-(val x * ξ (z-x)))
  have φ1 : ∀ x z, ‖φ x z‖ ≤ 1 := by
    intro x z
    simp only [φ]
    rw [norm_mul, norm_mul, ee_norm, mul_one]
    exact mul_le_one₀ (hf2 _) (norm_nonneg _) (hC _)
  let I : G → G → ℂ := fun x z0 => ∑ q, (v q : ℂ) * φ x (z0+q)
  have t1 : ∀ x, ∑ z0, I x z0 = (V : ℂ) * ∑ z, φ x z := by
    intro x
    simp only [I]
    rw [sum_comm, hV, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight q) _ _ (fun _ => rfl)
  have t2 : V * k * (Fintype.card G : ℝ)^2 ≤ ∑ z0, ∑ x, ‖I x z0‖ := by
    rw [sum_comm]
    calc V * k * (Fintype.card G : ℝ)^2 = V * (k * (Fintype.card G : ℝ)^2) := by ring
      _ ≤ V * ‖∑ x, ∑ z, f x * φ x z‖ := by gcongr
      _ = ‖∑ x, f x * ∑ z0, I x z0‖ := by
        rw [← Real.norm_of_nonneg hV0.le, ← Complex.norm_real, ← norm_mul, mul_sum]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [t1, ← mul_sum]; ring
      _ ≤ _ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
        rw [norm_mul]
        calc _ ≤ 1 * ‖∑ z0, I x z0‖ := by gcongr; exact hf x
          _ ≤ _ := by rw [one_mul]; exact norm_sum_le _ _
  obtain ⟨z0, hz0⟩ := exists_avg (fun z0 => ∑ x, ‖I x z0‖) (V * k * Fintype.card G) (by nlinarith)
  have t3 : k^2 * V^2 * Fintype.card G ≤ ∑ x, ‖I x z0‖^2 := by
    have a1 : (∑ x, ‖I x z0‖)^2 ≤ Fintype.card G * ∑ x, ‖I x z0‖^2 := sq_sum_le_card_mul_sum_sq
    have a2 : (V * k * Fintype.card G)^2 ≤ (∑ x, ‖I x z0‖)^2 := pow_le_pow_left₀ (by positivity) hz0 2
    have : (Fintype.card G : ℝ) * (k^2 * V^2 * Fintype.card G) ≤ Fintype.card G * ∑ x, ‖I x z0‖^2 := by nlinarith
    exact le_of_mul_le_mul_left this hn
  let R : G → ℂ := fun s => ∑ q, ∑ q', (v q : ℂ) * v q' * (φ (s+(q+q')) (z0+q) * star (φ (s+(q+q')) (z0+q')))
  have t4 : ((∑ x, ‖I x z0‖^2 : ℝ) : ℂ) = ∑ s, R s := by
    have : ∀ x, ((‖I x z0‖^2 : ℝ) : ℂ) = ∑ q, ∑ q', (v q : ℂ) * v q' * (φ x (z0+q) * star (φ x (z0+q'))) := by
      intro x
      have e : ((‖I x z0‖^2 : ℝ) : ℂ) = I x z0 * star (I x z0) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [e]
      simp only [I]
      rw [star_sum, sum_mul_sum]
      refine sum_congr rfl fun q _ => sum_congr rfl fun q' _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    rw [Complex.ofReal_sum]
    simp_rw [this]
    simp only [R]
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun s q => ∑ q', (v q : ℂ) * v q' * (φ (s+(q+q')) (z0+q) * star (φ (s+(q+q')) (z0+q'))))]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun s q' => (v q : ℂ) * v q' * (φ (s+(q+q')) (z0+q) * star (φ (s+(q+q')) (z0+q'))))]
    refine sum_congr rfl fun q' _ => ?_
    exact (Fintype.sum_equiv (Equiv.addRight (q+q')) _ _ (fun _ => rfl)).symm
  have R1 : ∀ s, ‖R s‖ ≤ V^2 := by
    intro s
    simp only [R]
    rw [sq, hV, sum_mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => (norm_sum_le _ _).trans (sum_le_sum fun q' _ => ?_))
    rw [norm_mul, norm_mul, norm_mul, nv, nv, norm_star]
    have a1 := φ1 (s+(q+q')) (z0+q)
    have a2 := φ1 (s+(q+q')) (z0+q')
    have a3 : ‖φ (s+(q+q')) (z0+q)‖ * ‖φ (s+(q+q')) (z0+q')‖ ≤ 1 := mul_le_one₀ a1 (norm_nonneg _) a2
    have := mul_nonneg (v0 q) (v0 q')
    nlinarith
  obtain ⟨s, hs, hsR⟩ := exists_good R Gd (V^2) (k^2) (by positivity) (by positivity) R1 hbad (by
    rw [← t4, Complex.norm_real]
    exact t3.trans (le_abs_self _))
  refine ⟨fun q => f2 (z0+q) * star (C (z0-s-q)) * ee (-(val s * L q) - P q * L q),
    fun q' => star (f2 (z0+q')) * C (z0-s-q') * ee (val s * L q' + P q' * L q'), ?_, ?_, ?_⟩
  · intro x
    rw [norm_mul, norm_mul, ee_norm, mul_one, norm_star]
    exact mul_le_one₀ (hf2 _) (norm_nonneg _) (hC _)
  · intro x
    rw [norm_mul, norm_mul, ee_norm, mul_one, norm_star]
    exact mul_le_one₀ (hf2 _) (norm_nonneg _) (hC _)
  · refine hsR.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun q _ => sum_congr rfl fun q' _ => ?_
    by_cases h1 : v q = 0
    · simp [h1]
    by_cases h2 : v q' = 0
    · simp [h2]
    have n1 := vs _ h1
    have n2 := vs _ h2
    have e1 : z0 + q - (s+(q+q')) = z0 - s - q' := by abel
    have e2 : z0 + q' - (s+(q+q')) = z0 - s - q := by abel
    simp only [φ]
    rw [e1, e2]
    by_cases c1 : C (z0-s-q') = 0
    · simp [c1]
    by_cases c2 : C (z0-s-q) = 0
    · simp [c2]
    have hηs : ν (q+q') ≤ η := by
      have := h.add q q'
      have : 2/N = 1/N + 1/N := by ring
      linarith
    rw [hξ _ _ c1 (by linarith), hξ _ _ c2 (by linarith), hval s hs _ hηs, h.Padd _ _ (by linarith)]
    rw [star_mul', star_mul', ee_star]
    have key : ee (-((val s + (P q + P q')) * (ξ (z0-s) - L q'))) * ee (- -((val s + (P q + P q')) * (ξ (z0-s) - L q))) =
      ee (-(val s * L q) - P q * L q) * ee (val s * L q' + P q' * L q') * ee (P q * L q' - P q' * L q) := by
      rw [← ee_add, ← ee_add, ← ee_add]; congr 1; ring
    calc _ = (v q : ℂ) * v q' * (f2 (z0+q) * C (z0-s-q')) * (star (f2 (z0+q')) * star (C (z0-s-q))) *
        (ee (-((val s + (P q + P q')) * (ξ (z0-s) - L q'))) * ee (- -((val s + (P q + P q')) * (ξ (z0-s) - L q)))) := by ring
      _ = _ := by rw [key]; ring

/-- second use: `x = x0 + p`, `z = z0 + 2 d` with `d` in the set of `sym` -/
theorem second {ν P L : G → ℝ} (h : Loc ν P L) (f f2 C : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hf2 : ∀ x, ‖f2 x‖ ≤ 1) (hC : ∀ x, ‖C x‖ ≤ 1) (ξ val : G → ℝ) (Gd : Finset G) (η k : ℝ) (hk : 0 < k)
    (hξ : ∀ a w, C (a-w) ≠ 0 → ν w ≤ 1/8 → ξ (a-w) = ξ a - L w)
    (hval : ∀ s ∈ Gd, ∀ w, ν w ≤ η → val (s+w) = val s + P w)
    (hS : k * (Fintype.card G : ℝ)^2 ≤ ‖∑ x, ∑ z, f x * (f2 z * C (z-x) * ee (-(val x * ξ (z-x))))‖)
    (hbad : (#(univ \ Gd) : ℝ) ≤ k/4 * Fintype.card G)
    (D : Finset G) (hD : ∀ d ∈ D, ν d ≤ 1/32) (hinj : ∀ d ∈ D, ∀ d' ∈ D, d + d = d' + d' → d = d') (hD0 : 0 < #D)
    (w : G → ℝ) (w0 : ∀ p, 0 ≤ w p) (hw : ∀ p, w p ≠ 0 → ν p ≤ 1/32 ∧ ν p ≤ η) (W : ℝ) (hW : W = ∑ p, w p) (hW0 : 0 < W)
    (hom : ∀ p, w p ≠ 0 → ∀ d ∈ D, ‖1 - ee (P p * L d - P d * L p)‖ ≤ k/4) :
    ∃ x0 ∈ Gd, ∃ (ξ0 : ℝ) (ψ : AddChar G ℂ), k/4 * W * #D ≤
      Fintype.card G * ‖∑ p, (w p : ℂ) * f (x0+p) * ee (-(P p * ξ0) + val x0 * L p + P p * L p / 2) * ψ p‖ := by
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD0' : (0:ℝ) < #D := by exact_mod_cast hD0
  have nw : ∀ q, ‖(w q : ℂ)‖ = w q := fun q => by rw [Complex.norm_real, Real.norm_of_nonneg (w0 q)]
  let Φ : G → G → ℂ := fun x z => f x * (f2 z * C (z-x) * ee (-(val x * ξ (z-x))))
  have Φ1 : ∀ x z, ‖Φ x z‖ ≤ 1 := by
    intro x z
    simp only [Φ]
    rw [norm_mul, norm_mul, norm_mul, ee_norm, mul_one]
    exact mul_le_one₀ (hf _) (by positivity) (mul_le_one₀ (hf2 _) (norm_nonneg _) (hC _))
  let T : G → G → ℂ := fun x0 z0 => ∑ p, ∑ d ∈ D, (w p : ℂ) * Φ (x0+p) (z0+(d+d))
  have T1 : ∀ x0 z0, ‖T x0 z0‖ ≤ W * #D := by
    intro x0 z0
    simp only [T]
    rw [hW, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => (norm_sum_le _ _).trans ?_)
    calc _ ≤ ∑ d ∈ D, w p := by
          refine sum_le_sum fun d _ => ?_
          rw [norm_mul, nw]
          exact mul_le_of_le_one_right (w0 p) (Φ1 _ _)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have tot : ∑ x0, ∑ z0, T x0 z0 = (W * #D : ℂ) * ∑ x, ∑ z, Φ x z := by
    have e0 : ∀ p d, ∑ x0, ∑ z0, Φ (x0+p) (z0+(d+d)) = ∑ x, ∑ z, Φ x z := by
      intro p d
      rw [Fintype.sum_equiv (Equiv.addRight p) (fun x0 => ∑ z0, Φ (x0+p) (z0+(d+d))) (fun x => ∑ z0, Φ x (z0+(d+d))) (fun _ => rfl)]
      refine sum_congr rfl fun x _ => ?_
      exact Fintype.sum_equiv (Equiv.addRight (d+d)) _ _ (fun _ => rfl)
    simp only [T]
    calc _ = ∑ p, ∑ d ∈ D, ∑ x0, ∑ z0, (w p : ℂ) * Φ (x0+p) (z0+(d+d)) := by
          rw [sum_congr rfl (fun x0 _ => sum_comm), sum_comm]
          refine sum_congr rfl fun p _ => ?_
          rw [sum_congr rfl (fun x0 _ => sum_comm), sum_comm]
      _ = ∑ p, ∑ d ∈ D, (w p : ℂ) * ∑ x, ∑ z, Φ x z := by
          refine sum_congr rfl fun p _ => sum_congr rfl fun d _ => ?_
          rw [← e0 p d, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
      _ = _ := by
          simp_rw [sum_const, nsmul_eq_mul, ← mul_assoc]
          rw [← sum_mul, ← mul_sum, hW, Complex.ofReal_sum]; ring
  obtain ⟨x0, hx0, hx⟩ := exists_good (fun x0 => ∑ z0, T x0 z0) Gd (Fintype.card G * (W * #D)) k (by positivity) hk (by
      intro s
      refine (norm_sum_le _ _).trans ((sum_le_sum fun z _ => T1 s z).trans ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]) hbad (by
      rw [tot, norm_mul]
      have : ‖(W * #D : ℂ)‖ = W * #D := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hW0.le]; simp
      rw [this]
      calc _ = W * #D * (k * (Fintype.card G : ℝ)^2) := by ring
        _ ≤ _ := by gcongr)
  obtain ⟨z0, hz0⟩ := exists_avg (fun z0 => ‖T x0 z0‖) (k/2 * (W * #D)) (by
    refine le_trans (le_of_eq (by ring)) (hx.trans (norm_sum_le _ _)))
  set ξ0 := ξ (z0-x0) with hξ0
  let F : G → ℂ := fun p => (w p : ℂ) * f (x0+p) * ee (-(P p * ξ0) + val x0 * L p + P p * L p / 2)
  let g : G → ℂ := fun d => f2 (z0+(d+d)) * ee (-(val x0 * ξ0) - 2 * val x0 * L d - 2 * P d * L d)
  let H : G → ℂ := fun s => C (z0 - x0 + s) * ee (P s * L s / 2)
  have g1 : ∀ d, ‖g d‖ ≤ 1 := by
    intro d; simp only [g]; rw [norm_mul, ee_norm, mul_one]; exact hf2 _
  have H1 : ∀ d, ‖H d‖ ≤ 1 := by
    intro d; simp only [H]; rw [norm_mul, ee_norm, mul_one]; exact hC _
  have term : ∀ p, ∀ d ∈ D, ‖(w p : ℂ) * Φ (x0+p) (z0+(d+d)) - F p * g d * H (d+d-p)‖ ≤ w p * (k/4) := by
    intro p d hd
    by_cases hp : w p = 0
    · simp [hp, F]
    obtain ⟨n1, n2⟩ := hw p hp
    have n3 := hD d hd
    have n4 := h.add d d
    by_cases c1 : C (z0-x0 - (p-(d+d))) = 0
    · have e1 : z0 + (d+d) - (x0+p) = z0-x0 - (p-(d+d)) := by abel
      have e2 : z0 - x0 + (d+d-p) = z0-x0 - (p-(d+d)) := by abel
      simp only [Φ, H, e1, e2, c1]
      simp
      have := w0 p
      positivity
    have n5 : ν (p-(d+d)) ≤ 1/8 := by have := h.sub p (d+d); linarith
    have e1 : z0 + (d+d) - (x0+p) = z0-x0 - (p-(d+d)) := by abel
    have e2 : z0 - x0 + (d+d-p) = z0-x0 - (p-(d+d)) := by abel
    have Φe : Φ (x0+p) (z0+(d+d)) = f (x0+p) * (f2 (z0+(d+d)) * C (z0-x0 - (p-(d+d))) *
        ee (-((val x0 + P p) * (ξ0 - (L p - (L d + L d)))))) := by
      simp only [Φ]
      rw [e1, hξ _ _ c1 n5, hval x0 hx0 p n2, h.Lsub _ _ (by linarith), h.Ladd d d (by linarith)]
    have Fe : F p * g d * H (d+d-p) = (w p : ℂ) * (f (x0+p) * (f2 (z0+(d+d)) * C (z0-x0 - (p-(d+d))) *
        ee (-((val x0 + P p) * (ξ0 - (L p - (L d + L d)))) + (P p * L d - P d * L p)))) := by
      simp only [F, g, H]
      rw [e2, h.Psub _ _ (by linarith), h.Lsub _ _ (by linarith), h.Ladd d d (by linarith), h.Padd d d (by linarith)]
      have : ee (-((val x0 + P p) * (ξ0 - (L p - (L d + L d)))) + (P p * L d - P d * L p)) =
        ee (-(P p * ξ0) + val x0 * L p + P p * L p / 2) * ee (-(val x0 * ξ0) - 2 * val x0 * L d - 2 * P d * L d) *
        ee ((P d + P d - P p) * (L d + L d - L p) / 2) := by
        rw [← ee_add, ← ee_add]; congr 1; ring
      rw [this]; ring
    rw [Fe, Φe, ee_add]
    have : (w p : ℂ) * (f (x0+p) * (f2 (z0+(d+d)) * C (z0-x0 - (p-(d+d))) * ee (-((val x0 + P p) * (ξ0 - (L p - (L d + L d))))))) -
      (w p : ℂ) * (f (x0+p) * (f2 (z0+(d+d)) * C (z0-x0 - (p-(d+d))) *
        (ee (-((val x0 + P p) * (ξ0 - (L p - (L d + L d))))) * ee (P p * L d - P d * L p)))) =
      (w p : ℂ) * (f (x0+p) * (f2 (z0+(d+d)) * C (z0-x0 - (p-(d+d))) * ee (-((val x0 + P p) * (ξ0 - (L p - (L d + L d))))))) *
        (1 - ee (P p * L d - P d * L p)) := by ring
    rw [this, ← Φe, norm_mul, norm_mul, nw]
    have a1 := Φ1 (x0+p) (z0+(d+d))
    have a2 := hom p hp d hd
    have a3 := w0 p
    calc _ ≤ w p * 1 * (k/4) := by gcongr
      _ = _ := by ring
  have T2 : ‖T x0 z0 - ∑ p, ∑ d ∈ D, F p * g d * H (d+d-p)‖ ≤ k/4 * (W * #D) := by
    simp only [T]
    simp_rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ => (norm_sum_le _ _).trans (sum_le_sum fun d hd => term p d hd)).trans ?_)
    simp_rw [sum_const, nsmul_eq_mul]
    rw [← mul_sum, ← sum_mul, ← hW]
    exact le_of_eq (by ring)
  have T3 : k/4 * (W * #D) ≤ ‖∑ p, ∑ d ∈ D, F p * g d * H (d+d-p)‖ := by
    have := norm_sub_norm_le (T x0 z0) (∑ p, ∑ d ∈ D, F p * g d * H (d+d-p))
    linarith
  let g' : G → ℂ := fun q => ∑ d ∈ D with d + d = q, g d
  have g'1 : ∀ q, ‖g' q‖ ≤ 1 := by
    intro q
    have hc : #(D.filter (fun d => d + d = q)) ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      rw [mem_filter] at ha hb
      exact hinj a ha.1 b hb.1 (ha.2.trans hb.2.symm)
    simp only [g']
    refine (norm_sum_le _ _).trans ((sum_le_sum fun d _ => g1 d).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hc
  have conv : ∑ p, ∑ d ∈ D, F p * g d * H (d+d-p) = ∑ p, ∑ q, F p * g' q * H (q-p) := by
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_fiberwise D (fun d => d + d) (fun d => F p * g d * H (d+d-p))]
    refine sum_congr rfl fun q _ => ?_
    simp only [g']
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [(mem_filter.mp hd).2]
  rw [conv] at T3
  obtain ⟨ψ, hψ⟩ := fourier F g' H g'1 H1 (k/4 * (W * #D) / Fintype.card G) (by
    rw [div_mul_cancel₀ _ hn.ne']; exact T3)
  refine ⟨x0, hx0, ξ0, ψ, ?_⟩
  rw [div_le_iff₀ hn] at hψ
  refine le_trans (le_of_eq (by ring)) (hψ.trans (le_of_eq (mul_comm _ _)))

/- concrete part: the Bohr set in ZMod n -/
noncomputable def fr (z : ℝ) : ℝ := z - round z

theorem fr_unique {z w : ℝ} (k : ℤ) (h : z = w + k) (hw : |w| < 1/2) : fr z = w := by
  have : round w = 0 := by
    rw [round_eq_zero_iff]
    rw [abs_lt] at hw
    exact ⟨by linarith, by linarith⟩
  unfold fr; rw [h, round_add_intCast, this]; push_cast; ring
theorem fr_le {z w : ℝ} (k : ℤ) (h : z = w + k) : |fr z| ≤ |w| := by
  unfold fr
  refine (round_le z k).trans (le_of_eq ?_)
  rw [h]; congr 1; ring
theorem fr_half (z : ℝ) : |fr z| ≤ 1/2 := abs_sub_round z
theorem fr_add_int (z : ℝ) (k : ℤ) : fr (z + k) = fr z := by
  unfold fr; rw [round_add_intCast]; push_cast; ring
theorem fr_spec (z : ℝ) : z = fr z + (round z : ℤ) := by unfold fr; ring
theorem fr_fr (z : ℝ) : fr (fr z) = fr z := by
  conv_rhs => rw [fr_spec z, fr_add_int]

section zm
variable {n : ℕ} [NeZero n]

theorem val_add' (p q : ZMod n) : ∃ j : ℤ, ((p+q).val : ℝ) = p.val + q.val + n * j := by
  refine ⟨-(((p.val + q.val) / n : ℕ) : ℤ), ?_⟩
  rw [Int.cast_neg, Int.cast_natCast]
  have h := Nat.mod_add_div (p.val + q.val) n
  rw [← ZMod.val_add] at h
  have h' : (((p+q).val + n * ((p.val + q.val) / n) : ℕ) : ℝ) = ((p.val + q.val : ℕ) : ℝ) := by rw [h]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add] at h'
  linarith
theorem val_sub' (p q : ZMod n) : ∃ j : ℤ, ((p-q).val : ℝ) = p.val - q.val + n * j := by
  obtain ⟨j, hj⟩ := val_add' (p-q) q
  rw [sub_add_cancel] at hj
  exact ⟨-j, by push_cast; linarith⟩

noncomputable def sg (t : ℝ) (p : ZMod n) : ℝ := fr (t * p.val)

def Isn (n : ℕ) (t : ℝ) : Prop := ∃ z : ℤ, (n:ℝ) * t = z

theorem t_add {t : ℝ} (ht : Isn n t) (p q : ZMod n) : ∃ j : ℤ, t * ((p+q).val : ℝ) = t * p.val + t * q.val + j := by
  obtain ⟨z, hz⟩ := ht
  obtain ⟨j, hj⟩ := val_add' p q
  refine ⟨z * j, ?_⟩
  rw [hj]; push_cast; rw [← hz]; ring
theorem t_sub {t : ℝ} (ht : Isn n t) (p q : ZMod n) : ∃ j : ℤ, t * ((p-q).val : ℝ) = t * p.val - t * q.val + j := by
  obtain ⟨z, hz⟩ := ht
  obtain ⟨j, hj⟩ := val_sub' p q
  refine ⟨z * j, ?_⟩
  rw [hj]; push_cast; rw [← hz]; ring

theorem t_add_sg {t : ℝ} (ht : Isn n t) (p q : ZMod n) : ∃ j : ℤ, t * ((p+q).val : ℝ) = (sg t p + sg t q) + j := by
  obtain ⟨j, hj⟩ := t_add ht p q
  refine ⟨j + round (t * p.val) + round (t * q.val), ?_⟩
  rw [hj]; unfold sg fr; push_cast; ring
theorem t_sub_sg {t : ℝ} (ht : Isn n t) (p q : ZMod n) : ∃ j : ℤ, t * ((p-q).val : ℝ) = (sg t p - sg t q) + j := by
  obtain ⟨j, hj⟩ := t_sub ht p q
  refine ⟨j + round (t * p.val) - round (t * q.val), ?_⟩
  rw [hj]; unfold sg fr; push_cast; ring

theorem sg_add {t : ℝ} (ht : Isn n t) {p q : ZMod n} (h : |sg t p| + |sg t q| < 1/2) : sg t (p+q) = sg t p + sg t q := by
  obtain ⟨j, hj⟩ := t_add_sg ht p q
  exact fr_unique j hj (lt_of_le_of_lt (abs_add_le _ _) h)
theorem sg_sub {t : ℝ} (ht : Isn n t) {p q : ZMod n} (h : |sg t p| + |sg t q| < 1/2) : sg t (p-q) = sg t p - sg t q := by
  obtain ⟨j, hj⟩ := t_sub_sg ht p q
  exact fr_unique j hj (lt_of_le_of_lt (abs_sub _ _) h)
theorem sg_add_le {t : ℝ} (ht : Isn n t) (p q : ZMod n) : |sg t (p+q)| ≤ |sg t p| + |sg t q| := by
  obtain ⟨j, hj⟩ := t_add_sg ht p q
  exact (fr_le j hj).trans (abs_add_le _ _)
theorem sg_sub_le {t : ℝ} (ht : Isn n t) (p q : ZMod n) : |sg t (p-q)| ≤ |sg t p| + |sg t q| := by
  obtain ⟨j, hj⟩ := t_sub_sg ht p q
  exact (fr_le j hj).trans (abs_sub _ _)

variable {r : ℕ}
noncomputable def TT (n : ℕ) (t : Fin r → ℝ) : Option (Fin r) → ℝ := fun o => o.elim (1/(n:ℝ)) t
noncomputable def nu (t : Fin r → ℝ) (p : ZMod n) : ℝ := ‖fun o : Option (Fin r) => sg (TT n t o) p‖
noncomputable def PP (p : ZMod n) : ℝ := n * sg (1/(n:ℝ)) p
noncomputable def LL (t b : Fin r → ℝ) (p : ZMod n) : ℝ := ∑ i, b i * sg (t i) p

omit [NeZero n] in
theorem le_nu (t : Fin r → ℝ) (p : ZMod n) (o : Option (Fin r)) : |sg (TT n t o) p| ≤ nu t p :=
  norm_le_pi_norm (fun o : Option (Fin r) => sg (TT n t o) p) o
omit [NeZero n] in
theorem nu_nn (t : Fin r → ℝ) (p : ZMod n) : 0 ≤ nu t p := norm_nonneg _
omit [NeZero n] in
theorem nu_le {t : Fin r → ℝ} {p : ZMod n} {a : ℝ} (ha : 0 ≤ a) (h : ∀ o, |sg (TT n t o) p| ≤ a) : nu t p ≤ a :=
  (pi_norm_le_iff_of_nonneg ha).mpr h

theorem isn_last : Isn n (1/(n:ℝ)) := ⟨1, by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast; field_simp⟩
theorem isn_TT {t : Fin r → ℝ} (ht : ∀ i, Isn n (t i)) (o : Option (Fin r)) : Isn n (TT n t o) := by
  cases o with
  | none => exact isn_last
  | some i => exact ht i

theorem loc {t : Fin r → ℝ} (ht : ∀ i, Isn n (t i)) (b : Fin r → ℝ) : Loc (nu t : ZMod n → ℝ) PP (LL t b) where
  nn := nu_nn t
  sub p q := nu_le (add_nonneg (nu_nn _ _) (nu_nn _ _)) fun o =>
    (sg_sub_le (isn_TT ht o) p q).trans (add_le_add (le_nu _ _ _) (le_nu _ _ _))
  add p q := nu_le (add_nonneg (nu_nn _ _) (nu_nn _ _)) fun o =>
    (sg_add_le (isn_TT ht o) p q).trans (add_le_add (le_nu _ _ _) (le_nu _ _ _))
  Padd p q h := by
    unfold PP
    rw [sg_add isn_last (lt_of_le_of_lt (add_le_add (le_nu t p none) (le_nu t q none)) h)]; ring
  Psub p q h := by
    unfold PP
    rw [sg_sub isn_last (lt_of_le_of_lt (add_le_add (le_nu t p none) (le_nu t q none)) h)]; ring
  Ladd p q h := by
    unfold LL
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sg_add (ht i) (lt_of_le_of_lt (add_le_add (le_nu t p (some i)) (le_nu t q (some i))) h)]; ring
  Lsub p q h := by
    unfold LL
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sg_sub (ht i) (lt_of_le_of_lt (add_le_add (le_nu t p (some i)) (le_nu t q (some i))) h)]; ring

/-- box pigeonhole -/
theorem count {t : Fin r → ℝ} (ht : ∀ i, Isn n (t i)) (M : ℕ) (hM : 0 < M) :
    n ≤ #((univ : Finset (ZMod n)).filter (fun p => nu t p ≤ 1/M)) * M^(r+1) := by
  classical
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  let box : ZMod n → (Option (Fin r) → Fin M) := fun p o => ⟨⌊(M:ℝ) * Int.fract (TT n t o * p.val)⌋₊, by
    rw [Nat.floor_lt (mul_nonneg hM'.le (Int.fract_nonneg _))]
    have := Int.fract_lt_one (TT n t o * (p.val:ℝ))
    nlinarith⟩
  have h := card_le_mul_card_image_of_maps_to (s := (univ : Finset (ZMod n))) (t := univ) (f := box) (fun _ _ => mem_univ _)
    (#((univ : Finset (ZMod n)).filter (fun p => nu t p ≤ 1/M))) (by
      intro b _
      rcases (univ.filter (fun a => box a = b)).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
      · rw [he]; simp
      refine card_le_card_of_injOn (fun x => x - x0) ?_ (fun x _ y _ hxy => sub_left_injective hxy)
      intro x hx
      have hx : box x = b := by simpa using hx
      have hx0 : box x0 = b := by simpa using hx0
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      refine nu_le (by positivity) fun o => ?_
      obtain ⟨j, hj⟩ := t_sub (isn_TT ht o) x x0
      have e : TT n t o * ((x-x0).val : ℝ) = (Int.fract (TT n t o * x.val) - Int.fract (TT n t o * x0.val)) +
          ((j + ⌊TT n t o * x.val⌋ - ⌊TT n t o * x0.val⌋ : ℤ) : ℝ) := by
        rw [hj]; unfold Int.fract; push_cast; ring
      refine (fr_le _ e).trans ?_
      have hb := congrArg (fun g => (g o).val) (hx.trans hx0.symm)
      simp only [box] at hb
      have f1 := Nat.floor_le (mul_nonneg hM'.le (Int.fract_nonneg (TT n t o * (x.val:ℝ))))
      have f2 := Nat.lt_floor_add_one ((M:ℝ) * Int.fract (TT n t o * (x.val:ℝ)))
      have f3 := Nat.floor_le (mul_nonneg hM'.le (Int.fract_nonneg (TT n t o * (x0.val:ℝ))))
      have f4 := Nat.lt_floor_add_one ((M:ℝ) * Int.fract (TT n t o * (x0.val:ℝ)))
      rw [hb] at f1 f2
      rw [le_div_iff₀ hM']
      conv_lhs => rw [← abs_of_pos hM', ← abs_mul]
      rw [abs_le]
      constructor <;> nlinarith)
  simpa [ZMod.card] using h

theorem dbl_inj {t : Fin r → ℝ} {d d' : ZMod n} (h : nu t d ≤ 1/32) (h' : nu t d' ≤ 1/32) (e : d + d = d' + d') : d = d' := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have a1 := (le_nu t d none).trans h
  have a2 := (le_nu t d' none).trans h'
  have a1 : |sg (1/(n:ℝ)) d| ≤ 1/32 := a1
  have a2 : |sg (1/(n:ℝ)) d'| ≤ 1/32 := a2
  have e1 := sg_add (isn_last (n := n)) (p := d) (q := d) (by linarith)
  have e2 := sg_add (isn_last (n := n)) (p := d') (q := d') (by linarith)
  rw [e, e2] at e1
  have e3 : sg (1/(n:ℝ)) d = sg (1/(n:ℝ)) d' := by linarith
  unfold sg fr at e3
  have e4 : (d.val : ℝ) = d'.val + n * ((round (1/(n:ℝ) * d.val) - round (1/(n:ℝ) * d'.val) : ℤ) : ℝ) := by
    push_cast
    field_simp at e3 ⊢
    linarith
  have e5 : (d.val : ℤ) = d'.val + n * (round (1/(n:ℝ) * d.val) - round (1/(n:ℝ) * d'.val) : ℤ) := by exact_mod_cast e4
  have e6 := congrArg (fun z : ℤ => (z : ZMod n)) e5
  push_cast at e6
  simpa using e6

noncomputable def good (n : ℕ) [NeZero n] (η : ℝ) : Finset (ZMod n) :=
  univ.filter (fun s => n * η ≤ (s.val : ℝ) ∧ (s.val : ℝ) + n * η < n)

theorem good_val {t : Fin r → ℝ} {η : ℝ} (s : ZMod n) (hs : s ∈ good n η) (w : ZMod n) (hw : nu t w ≤ η) :
    ((s+w).val : ℝ) = s.val + PP w := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨h1, h2⟩ := (mem_filter.mp hs).2
  have a1 : |sg (1/(n:ℝ)) w| ≤ η := (le_nu t w none).trans hw
  have a2 : |PP w| ≤ n * η := by
    unfold PP; rw [abs_mul, abs_of_pos hn]; gcongr
  obtain ⟨j, hj⟩ := val_add' s w
  have e : (w.val : ℝ) = PP w + n * round (1/(n:ℝ) * w.val) := by
    unfold PP sg fr; field_simp; ring
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ((s+w).val : ℝ) = s.val + PP w + n * z :=
    ⟨round (1/(n:ℝ) * w.val) + j, by rw [hj]; push_cast; linarith⟩
  rw [abs_le] at a2
  have b1 : (0:ℝ) ≤ ((s+w).val : ℝ) := by positivity
  have b2 : ((s+w).val : ℝ) < n := by exact_mod_cast ZMod.val_lt _
  have c1 : (z:ℝ) < 1 := by
    by_contra hc; push Not at hc
    nlinarith
  have c2 : (-1:ℝ) < z := by
    by_contra hc; push Not at hc
    nlinarith
  have : z = 0 := by
    have c1' : z < 1 := by exact_mod_cast c1
    have c2' : -1 < z := by exact_mod_cast c2
    omega
  rw [hz, this]; simp

theorem good_bad {η : ℝ} (hη : 0 ≤ η) : (#(univ \ good n η) : ℝ) ≤ 2 * (n * η + 1) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set A := (univ : Finset (ZMod n)).filter (fun s => (s.val : ℝ) < n * η)
  set B := (univ : Finset (ZMod n)).filter (fun s => (n : ℝ) ≤ s.val + n * η)
  have hsub : univ \ good n η ⊆ A ∪ B := by
    intro s hs
    simp only [good, mem_sdiff, mem_univ, true_and, mem_filter, not_and_or, not_le, not_lt] at hs
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and]
    exact hs
  have hc : ((⌈(n:ℝ) * η⌉₊ : ℕ) : ℝ) ≤ n * η + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hA : #A ≤ ⌈(n:ℝ) * η⌉₊ := by
    rw [← card_range ⌈(n:ℝ) * η⌉₊]
    refine card_le_card_of_injOn (fun s => s.val) ?_ (fun x _ y _ h => ZMod.val_injective n h)
    intro s hs
    have hs : (s.val : ℝ) < n * η := by simpa [A] using hs
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_ceil.mpr hs
  have hB : #B ≤ ⌈(n:ℝ) * η⌉₊ := by
    rw [← card_range ⌈(n:ℝ) * η⌉₊]
    refine card_le_card_of_injOn (fun s => n - 1 - s.val) ?_ ?_
    · intro s hs
      have hs : (n : ℝ) ≤ s.val + n * η := by simpa [B] using hs
      simp only [coe_range, Set.mem_Iio]
      refine Nat.lt_ceil.mpr ?_
      have hv := ZMod.val_lt s
      have : ((n - 1 - s.val : ℕ) : ℝ) + 1 + s.val = n := by
        have : n - 1 - s.val + 1 + s.val = n := by omega
        exact_mod_cast this
      linarith
    · intro x _ y _ h
      have h1 := ZMod.val_lt x
      have h2 := ZMod.val_lt y
      simp only at h
      exact ZMod.val_injective n (by omega)
  have := (card_le_card hsub).trans ((card_union_le A B).trans (add_le_add hA hB))
  have : (#(univ \ good n η) : ℝ) ≤ ⌈(n:ℝ) * η⌉₊ + ⌈(n:ℝ) * η⌉₊ := by exact_mod_cast this
  linarith

/-- tents along a doubling chain -/
noncomputable def tent (z : ℝ) : ℝ := max 0 (1 - 8 * |fr z|)
theorem tent_nn (z : ℝ) : 0 ≤ tent z := le_max_left _ _
theorem tent_add_int (z : ℝ) (k : ℤ) : tent (z+k) = tent z := by unfold tent; rw [fr_add_int]
theorem tent_supp {z : ℝ} (h : tent z ≠ 0) : |fr z| < 1/8 := by
  by_contra hc; push Not at hc
  exact h (max_eq_left (by linarith))
theorem tent_ge {z : ℝ} (h : |z| ≤ 1/16) : 1/2 ≤ tent z := by
  have : |fr z| ≤ |z| := fr_le 0 (by simp)
  exact le_max_of_le_right (by linarith)

theorem chain (z : ℝ) (R : ℕ) (h : ∀ k ≤ R, tent (2^k * fr z) ≠ 0) : 2^R * |fr z| < 1/8 := by
  induction R with
  | zero =>
    have := tent_supp (h 0 le_rfl)
    simp only [pow_zero, one_mul, fr_fr] at this ⊢
    exact this
  | succ R ih =>
    have h1 := ih fun k hk => h k (by omega)
    have h2 := tent_supp (h (R+1) le_rfl)
    have e : |2^(R+1) * fr z| = 2 * (2^R * |fr z|) := by
      rw [abs_mul, abs_of_pos (by positivity)]; ring
    rw [fr_unique 0 (w := 2^(R+1) * fr z) (by simp) (by rw [e]; linarith)] at h2
    rw [abs_mul, abs_of_pos (by positivity)] at h2
    exact h2

noncomputable def win (t : Fin r → ℝ) (R : ℕ) (p : ZMod n) : ℝ :=
  ∏ j : Option (Fin r) × Fin (R+1), tent (2^(j.2:ℕ) * sg (TT n t j.1) p)

omit [NeZero n] in
theorem win_nn (t : Fin r → ℝ) (R : ℕ) (p : ZMod n) : 0 ≤ win t R p := prod_nonneg fun _ _ => tent_nn _

omit [NeZero n] in
theorem win_supp {t : Fin r → ℝ} {R : ℕ} {p : ZMod n} (h : win t R p ≠ 0) : nu t p ≤ 1/(8 * 2^R) := by
  unfold win at h
  rw [prod_ne_zero_iff] at h
  refine nu_le (by positivity) fun o => ?_
  have := chain (TT n t o * p.val) R fun k hk => h (o, ⟨k, by omega⟩) (mem_univ _)
  change 2^R * |sg (TT n t o) p| < 1/8 at this
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem win_sum {t : Fin r → ℝ} (ht : ∀ i, Isn n (t i)) (R : ℕ) :
    (n:ℝ) ≤ 2^((r+1)*(2*R+5)) * ∑ p : ZMod n, win t R p := by
  have h := count ht (16 * 2^R) (by positivity)
  set B := (univ : Finset (ZMod n)).filter (fun p => nu t p ≤ 1/((16 * 2^R : ℕ) : ℝ)) with hB
  have hw : ∀ p ∈ B, (1/2:ℝ)^((r+1)*(R+1)) ≤ win t R p := by
    intro p hp
    have hp := (mem_filter.mp hp).2
    unfold win
    have hc : (r+1)*(R+1) = #(univ : Finset (Option (Fin r) × Fin (R+1))) := by simp
    rw [hc, ← prod_const]
    refine prod_le_prod (fun _ _ => by norm_num) fun j _ => tent_ge ?_
    have h1 := (le_nu t p j.1).trans hp
    rw [abs_mul, abs_of_pos (by positivity)]
    have h2 : (2:ℝ)^(j.2:ℕ) ≤ 2^R := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2:ℝ)^R * (1/((16 * 2^R : ℕ) : ℝ)) := by gcongr
      _ = _ := by push_cast; field_simp
  have h1 : (#B : ℝ) * (1/2:ℝ)^((r+1)*(R+1)) ≤ ∑ p : ZMod n, win t R p := by
    rw [← nsmul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ hw).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => win_nn t R p)
  have h2 : (n:ℝ) ≤ #B * (16 * 2^R)^(r+1) := by exact_mod_cast h
  calc (n:ℝ) ≤ #B * (16 * 2^R)^(r+1) := h2
    _ = 2^((r+1)*(2*R+5)) * (#B * (1/2:ℝ)^((r+1)*(R+1))) := by
      have : (16 * 2^R : ℝ) = 2^(R+4) := by rw [pow_add]; norm_num; ring
      rw [this, ← pow_mul, one_div, inv_pow]
      have e : (2:ℝ)^((r+1)*(2*R+5)) = 2^((R+4)*(r+1)) * 2^((r+1)*(R+1)) := by rw [← pow_add]; congr 1; ring
      rw [e]; field_simp
    _ ≤ _ := by gcongr

theorem V_ge {t : Fin r → ℝ} (ht : ∀ i, Isn n (t i)) (N : ℕ) (hN : 0 < N) :
    (n:ℝ) ≤ 2 * (2*N)^(r+1) * ∑ p : ZMod n, vv (nu t) (N:ℝ) p := by
  have h := count ht (2 * N) (by positivity)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set B := (univ : Finset (ZMod n)).filter (fun p => nu t p ≤ 1/((2 * N : ℕ) : ℝ)) with hB
  have hw : ∀ p ∈ B, (1/2:ℝ) ≤ vv (nu t) (N:ℝ) p := by
    intro p hp
    have hp := (mem_filter.mp hp).2
    refine le_max_of_le_right ?_
    push_cast at hp
    have : (N:ℝ) * nu t p ≤ N * (1/(2*N)) := by gcongr
    have e : (N:ℝ) * (1/(2*N)) = 1/2 := by field_simp
    linarith
  have h1 : (#B : ℝ) * (1/2:ℝ) ≤ ∑ p : ZMod n, vv (nu t) (N:ℝ) p := by
    rw [← nsmul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ hw).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => vv_nn _ _ p)
  have h2 : (n:ℝ) ≤ #B * (2 * N)^(r+1) := by exact_mod_cast h
  calc (n:ℝ) ≤ #B * (2 * N)^(r+1) := h2
    _ = 2 * (2*N)^(r+1) * (#B * (1/2)) := by ring
    _ ≤ _ := by gcongr

theorem char_ee (ψ : AddChar (ZMod n) ℂ) : ∃ θ : ℝ, ∀ x : ZMod n, ψ x = ee (θ * x.val) := by
  refine ⟨(ψ 1).arg / (2*π), fun x => ?_⟩
  have h1 : ψ 1 = ee ((ψ 1).arg / (2*π)) := by
    have := Complex.norm_mul_exp_arg_mul_I (ψ 1)
    rw [norm_char, Complex.ofReal_one, one_mul] at this
    unfold ee
    rw [← this]
    congr 2
    rw [this]
    congr 1
    have := Real.pi_pos.ne'
    field_simp
  generalize (ψ 1).arg / (2*π) = θ at h1
  have h2 : ψ x = ψ 1 ^ x.val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [h2, h1]
  generalize x.val = m
  induction m with
  | zero => simp [ee_zero]
  | succ m ih =>
    rw [pow_succ, ih, ← ee_add]; congr 1; push_cast; ring
end zm

/-- the window and the phase of `second` have the shape asked for -/
theorem pack {n : ℕ} [NeZero n] {r : ℕ} {t : Fin r → ℝ} (ht : ∀ i, Isn n (t i)) (b : Fin r → ℝ) (f : ZMod n → ℂ) (R : ℕ) (η : ℝ)
    (hR : 1/(8 * 2^R) ≤ η) (x0 : ZMod n) (hx0 : x0 ∈ good n η) (ξ0 : ℝ) (ψ : AddChar (ZMod n) ℂ) :
    ∃ (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β : ℝ), m = (r+1)*(R+1) ∧
      ‖∑ p, (win t R p : ℂ) * f (x0+p) * ee (-(PP p * ξ0) + x0.val * LL t b p + PP p * LL t b p / 2) * ψ p‖ =
      ‖∑ x : ZMod n, f x*star (((∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|) : ℝ) : ℂ)*Complex.exp ((2*π*(α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j)) : ℝ)*Complex.I))‖ := by
  obtain ⟨θ, hθ⟩ := char_ee ψ
  let J := Option (Fin r) × Fin (R+1)
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let X : ℝ := x0.val
  let τJ : J → ℝ := fun j => 2^(j.2:ℕ) * TT n t j.1
  let μJ : J → ℝ := fun j => if j.2 = 0 then j.1.elim 0 (fun i => b i / 2) else 0
  let νJ : J → ℝ := fun j => if j.2 = 0 then j.1.elim 0 (fun i => b i * X / 2) else 0
  refine ⟨Fintype.card J, fun i => τJ (e.symm i), fun i => τJ (e.symm i) * X, fun i => μJ (e.symm i), fun i => νJ (e.symm i),
    fun _ _ => 0, -(∑ i, b i * t i)/2, ξ0 - θ, by simp [J], ?_⟩
  have shift : ∀ p : ZMod n, ∀ j : J, ∃ z : ℤ, τJ j * ((x0+p).val : ℝ) - τJ j * X = 2^(j.2:ℕ) * sg (TT n t j.1) p + z := by
    intro p j
    obtain ⟨z, hz⟩ := t_add (isn_TT ht j.1) x0 p
    refine ⟨2^(j.2:ℕ) * (z + round (TT n t j.1 * p.val)), ?_⟩
    have : τJ j * ((x0+p).val : ℝ) = 2^(j.2:ℕ) * (TT n t j.1 * ((x0+p).val : ℝ)) := by simp only [τJ]; ring
    rw [this, hz]
    simp only [τJ, X]; unfold sg fr; push_cast; ring
  have hprod : ∀ p : ZMod n, (∏ i, max 0 (1-8*|τJ (e.symm i)*((x0+p).val:ℝ)-τJ (e.symm i) * X-round (τJ (e.symm i)*((x0+p).val:ℝ)-τJ (e.symm i) * X)|)) = win t R p := by
    intro p
    rw [Equiv.prod_comp e.symm (fun j => max 0 (1-8*|τJ j*((x0+p).val:ℝ)-τJ j * X-round (τJ j*((x0+p).val:ℝ)-τJ j * X)|))]
    unfold win
    refine prod_congr rfl fun j _ => ?_
    obtain ⟨z, hz⟩ := shift p j
    rw [hz]
    exact tent_add_int _ z
  have hlin : ∀ x : ZMod n, (∑ i, (μJ (e.symm i) * (x.val:ℝ) + νJ (e.symm i)) * round (τJ (e.symm i)*(x.val:ℝ)-τJ (e.symm i) * X)) =
      ((x.val:ℝ) + X)/2 * ∑ i, b i * round (t i * (x.val:ℝ) - t i * X) := by
    intro x
    rw [Equiv.sum_comp e.symm (fun j => (μJ j * (x.val:ℝ) + νJ j) * round (τJ j*(x.val:ℝ)-τJ j * X))]
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp only [Fin.sum_univ_succ, μJ, νJ, τJ]
    simp [TT, Fin.succ_ne_zero]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => by ring
  let cst : ℝ := X * ξ0 - (∑ i, b i * t i) * X^2/2
  let C0 : ℂ := ψ (-x0) * ee cst
  have hC0 : ‖C0‖ = 1 := by simp only [C0]; rw [norm_mul, norm_char, ee_norm, one_mul]
  have key : ∀ p : ZMod n, (win t R p : ℂ) * f (x0+p) * ee (-(PP p * ξ0) + x0.val * LL t b p + PP p * LL t b p / 2) * ψ p =
      C0 * (f (x0+p) * star ((win t R p : ℂ) * ee (-(∑ i, b i * t i)/2 * ((x0+p).val:ℝ)^2 + (ξ0 - θ) * ((x0+p).val:ℝ) +
        (((x0+p).val:ℝ) + X)/2 * ∑ i, b i * round (t i * ((x0+p).val:ℝ) - t i * X)))) := by
    intro p
    by_cases hw : win t R p = 0
    · simp [hw]
    have hP : ((x0+p).val : ℝ) = X + PP p := good_val x0 hx0 p ((win_supp hw).trans hR)
    have hψ : ψ p = ψ (-x0) * ee (θ * ((x0+p).val:ℝ)) := by
      rw [← hθ, ← AddChar.map_add_eq_mul, neg_add_cancel_left]
    have hL : LL t b p = (∑ i, b i * t i) * PP p - ∑ i, b i * round (t i * ((x0+p).val:ℝ) - t i * X) := by
      unfold LL
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      obtain ⟨z, hz⟩ := t_add (ht i) x0 p
      have : sg (t i) p = fr (t i * ((x0+p).val:ℝ) - t i * X) := by
        rw [hz]; simp only [X]; unfold sg
        rw [show t i * (x0.val:ℝ) + t i * p.val + z - t i * x0.val = t i * p.val + z by ring, fr_add_int]
      rw [this]; unfold fr
      have : PP p = ((x0+p).val : ℝ) - X := by linarith
      rw [this]; ring
    rw [star_mul', ee_star, Complex.star_def, Complex.conj_ofReal, hψ, hL]
    generalize ∑ i, b i * (round (t i * ((x0+p).val:ℝ) - t i * X) : ℝ) = S2
    have : ee (-(PP p * ξ0) + x0.val * ((∑ i, b i * t i) * PP p - S2) + PP p * ((∑ i, b i * t i) * PP p - S2) / 2) * ee (θ * ((x0+p).val:ℝ)) =
      ee cst * ee (-(-(∑ i, b i * t i)/2 * ((x0+p).val:ℝ)^2 + (ξ0 - θ) * ((x0+p).val:ℝ) + (((x0+p).val:ℝ) + X)/2 * S2)) := by
      rw [← ee_add, ← ee_add, hP]
      congr 1
      simp only [cst]
      change -(PP p * ξ0) + X * ((∑ i, b i * t i) * PP p - S2) + PP p * ((∑ i, b i * t i) * PP p - S2) / 2 + θ * (X + PP p) = _
      ring
    calc _ = (win t R p : ℂ) * f (x0+p) * ψ (-x0) * (ee (-(PP p * ξ0) + x0.val * ((∑ i, b i * t i) * PP p - S2) + PP p * ((∑ i, b i * t i) * PP p - S2) / 2) * ee (θ * ((x0+p).val:ℝ))) := by ring
      _ = _ := by rw [this]; simp only [C0]; ring
  simp_rw [key]
  rw [← mul_sum, norm_mul, hC0, one_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft x0) _ _ fun p => ?_
  simp only [Equiv.coe_addLeft]
  rw [hprod p, hlin (x0+p)]
  simp only [zero_mul, sum_const_zero, add_zero]
  rfl

theorem unphase (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨0, by simp, by simp [h]⟩
  · refine ⟨(‖z‖ : ℂ) / z, ?_, by field_simp⟩
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]

theorem toCircle_ee (x : ℝ) : (AddCircle.toCircle ((x : ℝ) : UnitAddCircle) : ℂ) = ee x := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  unfold ee; congr 2; push_cast; ring

theorem equivIco_fr (z : ℝ) (h : |(AddCircle.equivIco 1 (-(1/2)) ((z : ℝ) : UnitAddCircle)).val| ≤ 1/16) :
    (AddCircle.equivIco 1 (-(1/2)) ((z : ℝ) : UnitAddCircle)).val = fr z := by
  have h1 : (((AddCircle.equivIco 1 (-(1/2)) ((z : ℝ) : UnitAddCircle)).val : ℝ) : UnitAddCircle) = (z : UnitAddCircle) :=
    AddCircle.coe_equivIco
  set w := (AddCircle.equivIco 1 (-(1/2)) ((z : ℝ) : UnitAddCircle)).val
  have h2 : ((z - w : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h1, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨k, hk⟩ := h2
  simp at hk
  exact (fr_unique k (by linarith) (by linarith)).symm

set_option maxHeartbeats 4000000 in
/-- numerical parameters -/
theorem params (y : ℝ) (hy : 2 ≤ y) (r : ℕ) (hr : (r:ℝ) ≤ y) (n : ℝ) (hn : exp ((y+10)^10) ≤ n) :
    ∃ N R : ℕ, 64 ≤ (N:ℝ) ∧ 2 * (n * (2/N) + 1) ≤ (exp (-y) * exp (-y))^2/4 * n ∧ 1/(8*2^R) ≤ 2/(N:ℝ) ∧
      (∀ V e : ℝ, 0 < V → n ≤ 2 * (2*N)^(r+1) * V → e * (((exp (-y) * exp (-y))^2/2)^2/2 * V) ≤ n * (N * (1/(8*2^R))) →
        e ≤ (exp (-y) * exp (-y))/4) ∧
      (∀ V W D S0 : ℝ, 0 < V → 0 < W → n ≤ 2 * (2*N)^(r+1) * V → n ≤ 2^((r+1)*(2*R+5)) * W →
        ((exp (-y) * exp (-y))^2/2)^2/2 * V ≤ D → (exp (-y) * exp (-y))/4 * W * D ≤ n * S0 → exp (-(y+10)^10) ≤ S0 / n) ∧
      (((r+1)*(R+1) : ℕ) : ℝ) ≤ (y+10)^10 := by
  have hk : exp (-y) * exp (-y) = exp (-(2*y)) := by rw [← exp_add]; congr 1; ring
  have hk4 : ((exp (-(2*y)))^2/2)^2/2 = exp (-(8*y))/8 := by
    rw [div_pow, ← exp_nat_mul, ← exp_nat_mul]
    have : ((2:ℕ):ℝ) * (((2:ℕ):ℝ) * -(2*y)) = -(8*y) := by push_cast; ring
    rw [this]; ring
  have hk2 : (exp (-(2*y)))^2 = exp (-(4*y)) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [hk, hk4, hk2]
  have e1 : (2.7:ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
  have e1' : exp 1 ≤ 2.72 := by have := exp_one_lt_d9; linarith
  have e5 : (66:ℝ) ≤ exp 5 := by
    have : exp 5 = (exp 1)^5 := by rw [← exp_nat_mul]; congr 1; norm_num
    rw [this]
    calc (66:ℝ) ≤ 2.7^5 := by norm_num
      _ ≤ _ := by gcongr
  have e4 : (32:ℝ) ≤ exp 4 := by
    have : exp 4 = (exp 1)^4 := by rw [← exp_nat_mul]; congr 1; norm_num
    rw [this]
    calc (32:ℝ) ≤ 2.7^4 := by norm_num
      _ ≤ _ := by gcongr
  have e2 : (2:ℝ) ≤ exp 1 := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = y + 5 := ⟨_, rfl⟩
  have hs7 : 7 ≤ s := by linarith
  have hbig : s^5 ≤ (y+10)^10 := by
    calc s^5 ≤ s^10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ _ := by apply pow_le_pow_left₀ (by linarith); linarith
  have hs2 : 49 ≤ s^2 := by nlinarith
  have hs3 : 49 * s ≤ s^3 := by nlinarith
  have hs5 : 49 * s^3 ≤ s^5 := by
    have : s^5 = s^2 * s^3 := by ring
    rw [this]; gcongr
  have hs23 : 7 * s^2 ≤ s^3 := by nlinarith [sq_nonneg s]
  have h4y : (9:ℝ) ≤ exp (4*y) := by have := add_one_le_exp (4*y); linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈32 * exp (4*y)⌉₊ := ⟨_, rfl⟩
  have hN1 : 32 * exp (4*y) ≤ N := by rw [hN]; exact Nat.le_ceil _
  have hN2 : (N:ℝ) < 32 * exp (4*y) + 1 := by rw [hN]; exact Nat.ceil_lt_add_one (by positivity)
  have hN0 : (0:ℝ) < N := by linarith
  have hN3 : 2 * (N:ℝ) ≤ exp (4*y+5) := by
    rw [exp_add]
    nlinarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈8 * s^2⌉₊ := ⟨_, rfl⟩
  have hR1 : 8 * s^2 ≤ R := by rw [hR]; exact Nat.le_ceil _
  have hR2 : (R:ℝ) < 8 * s^2 + 1 := by rw [hR]; exact Nat.ceil_lt_add_one (by positivity)
  have hR3 : exp (4 * s^2) ≤ 2^R := by
    have l2 : (1/2:ℝ) ≤ log 2 := by have := log_two_gt_d9; linarith
    rw [← Real.exp_log (show (0:ℝ) < 2^R by positivity), Real.log_pow]
    apply exp_le_exp.mpr
    nlinarith
  have hVb : ∀ V : ℝ, 0 < V → n ≤ 2 * (2*N)^(r+1) * V → n ≤ exp (1 + (y+1)*(4*y+5)) * V := by
    intro V hV h
    refine h.trans ?_
    have : (2*(N:ℝ))^(r+1) ≤ exp ((y+1)*(4*y+5)) := by
      calc (2*(N:ℝ))^(r+1) ≤ (exp (4*y+5))^(r+1) := by gcongr
        _ = exp (((r+1:ℕ):ℝ) * (4*y+5)) := by rw [← exp_nat_mul]
        _ ≤ _ := by
          apply exp_le_exp.mpr
          push_cast
          have : (0:ℝ) ≤ 4*y+5 := by linarith
          gcongr
    rw [exp_add]
    gcongr
  have hn0 : 0 < n := lt_of_lt_of_le (exp_pos _) hn
  have h8N : 8 * (N:ℝ) ≤ 2^R := by
    refine le_trans ?_ hR3
    calc 8 * (N:ℝ) ≤ exp 5 * exp (4*y+5) := by nlinarith [exp_pos (4*y+5)]
      _ = exp (4*y+10) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := by apply exp_le_exp.mpr; nlinarith
  refine ⟨N, R, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have a1 : 2/(N:ℝ) ≤ exp (-(4*y))/16 := by
      rw [div_le_div_iff₀ hN0 (by norm_num)]
      have : exp (-(4*y)) * exp (4*y) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos (-(4*y))]
    have a2 : 16 ≤ exp (-(4*y)) * n := by
      have : exp (4*y+4) ≤ n := by
        refine le_trans (exp_le_exp.mpr ?_) hn
        refine le_trans ?_ hbig
        nlinarith
      calc (16:ℝ) ≤ exp 4 := by linarith
        _ = exp (-(4*y)) * exp (4*y+4) := by rw [← exp_add]; congr 1; ring
        _ ≤ _ := by gcongr
    have a3 : n * (2/(N:ℝ)) ≤ n * (exp (-(4*y))/16) := by gcongr
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) hN0]
    nlinarith
  · intro V e hV h1 h2
    have h3 := hVb V hV h1
    have h4 : e * (exp (-(8*y))/8 * V) ≤ exp (1 + (y+1)*(4*y+5)) * V * (N * (1/(8*2^R))) :=
      h2.trans (by gcongr)
    have h5 : e * exp (-(8*y)) ≤ exp (1 + (y+1)*(4*y+5)) * N / 2^R := by
      have : V * (e * exp (-(8*y))) ≤ V * (exp (1 + (y+1)*(4*y+5)) * N / 2^R) := by
        have q1 : V * (e * exp (-(8*y))) = 8 * (e * (exp (-(8*y))/8 * V)) := by ring
        have q2 : V * (exp (1 + (y+1)*(4*y+5)) * N / 2^R) = 8 * (exp (1 + (y+1)*(4*y+5)) * V * (N * (1/(8*2^R)))) := by
          field_simp
        rw [q1, q2]; linarith
      exact le_of_mul_le_mul_left this hV
    have h6 : exp (1 + (y+1)*(4*y+5)) * N / 2^R ≤ exp (-(8*y)) * (exp (-(2*y))/4) := by
      rw [div_le_iff₀ (by positivity)]
      calc exp (1 + (y+1)*(4*y+5)) * N ≤ exp (1 + (y+1)*(4*y+5)) * exp (4*y+5) / 2 := by
            have := exp_pos (1 + (y+1)*(4*y+5)); nlinarith
        _ = exp (1 + (y+1)*(4*y+5) + (4*y+5)) / 2 := by rw [← exp_add]
        _ ≤ exp (4*s^2 - 10*y - 1) / 2 := by
            gcongr
            rw [hs]; nlinarith
        _ ≤ exp (-(8*y)) * (exp (-(2*y))/4) * exp (4 * s^2) := by
            have : exp (4*s^2 - 10*y - 1) * exp 1 = exp (-(8*y)) * exp (-(2*y)) * exp (4*s^2) := by
              rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
            have q := exp_pos (4*s^2 - 10*y - 1)
            nlinarith
        _ ≤ _ := by gcongr
    have h7 := h5.trans h6
    rw [mul_comm] at h7
    exact le_of_mul_le_mul_left h7 (exp_pos _)
  · intro V W D S hV hW h1 h2 h3 h4
    have v1 := hVb V hV h1
    have w1 : n ≤ exp ((y+1)*(16*s^2+7)) * W := by
      refine h2.trans ?_
      gcongr
      calc (2:ℝ)^((r+1)*(2*R+5)) ≤ (exp 1)^((r+1)*(2*R+5)) := by gcongr
        _ = exp ((((r+1)*(2*R+5) : ℕ):ℝ) * 1) := by rw [← exp_nat_mul]
        _ ≤ _ := by
          apply exp_le_exp.mpr
          push_cast
          rw [mul_one]
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    set a := exp (1 + (y+1)*(4*y+5)) with ha
    set d := exp ((y+1)*(16*s^2+7)) with hd
    have ap : 0 < a := exp_pos _
    have dp : 0 < d := exp_pos _
    have S1 : exp (-(2*y))/4 * W * (exp (-(8*y))/8 * V) ≤ n * S := by
      refine le_trans ?_ h4
      gcongr
    have S2 : exp (-(2*y)) * exp (-(8*y)) / 32 * (n * n) ≤ a * d * (n * S) := by
      have : n * n ≤ (a * V) * (d * W) := mul_le_mul v1 w1 hn0.le (by positivity)
      calc _ ≤ exp (-(2*y)) * exp (-(8*y)) / 32 * ((a * V) * (d * W)) := by gcongr
        _ = a * d * (exp (-(2*y))/4 * W * (exp (-(8*y))/8 * V)) := by ring
        _ ≤ _ := by gcongr
    have S3 : exp (-(2*y)) * exp (-(8*y)) / 32 ≤ a * d * (S / n) := by
      have : n * n * (exp (-(2*y)) * exp (-(8*y)) / 32) ≤ n * n * (a * d * (S / n)) := by
        have : n * n * (a * d * (S / n)) = a * d * (n * S) := by field_simp
        rw [this]; linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have S4 : a * d * exp (-(y+10)^10) ≤ exp (-(2*y)) * exp (-(8*y)) / 32 := by
      have q : a * d * exp (-(y+10)^10) * exp 4 ≤ exp (-(2*y)) * exp (-(8*y)) := by
        rw [ha, hd, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
        apply exp_le_exp.mpr
        have q1 : 1 + (y+1)*(4*y+5) + 10 * y + 4 ≤ 4 * s^2 := by rw [hs]; nlinarith
        have q2 : (y+1)*(16*s^2+7) ≤ s * (17 * s^2) := by
          apply mul_le_mul <;> nlinarith
        nlinarith
      have : 0 < a * d * exp (-(y+10)^10) := by positivity
      nlinarith
    have S5 := S4.trans S3
    exact le_of_mul_le_mul_left S5 (by positivity)
  · refine le_trans ?_ hbig
    push_cast
    calc ((r:ℝ)+1) * (R+1) ≤ s * (9 * s^2) := by
          apply mul_le_mul
          · linarith
          · linarith
          · positivity
          · linarith
      _ ≤ _ := by nlinarith

end OMAU3
open OMAU3 Real Finset
open scoped BigOperators
theorem child1_solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨10, by norm_num, ?_⟩
  intro n y f S r t c b a u hy hn hf hS hr htc hcorr
  simp only [Nat.cast_ofNat] at hn ⊢
  have hn0 : (0:ℝ) < (n:ℕ) := by exact_mod_cast n.pos
  have : NeZero (n:ℕ) := ⟨n.pos.ne'⟩
  have ht : ∀ i, Isn (n:ℕ) (t i) := fun i => (htc i).2.1
  let gg : Fin r → ZMod n → ℝ := fun i h => fr (((h.val:ℝ)-u.val)*t i-c i)
  let ξ : ZMod n → ℝ := fun h => a + ∑ i, gg i h * b i
  have hcorr' : ∀ h ∈ S, (∀ i, |gg i h| ≤ 1/16) ∧ exp (-y) * (n:ℕ) ≤ ‖∑ x, f x * star (f (x+h)) * ee (-(x.val * ξ h))‖ := by
    intro h hh
    obtain ⟨h1, h2⟩ := hcorr h hh
    have h3 := fun i => equivIco_fr _ (h1 i)
    refine ⟨fun i => ?_, ?_⟩
    · exact (congrArg abs (h3 i)).symm.le.trans (h1 i)
    · rw [Finset.expect_eq_sum_div_card, norm_div] at h2
      simp only [card_univ, ZMod.card, Complex.norm_natCast] at h2
      rw [le_div_iff₀ hn0] at h2
      refine h2.trans (le_of_eq ?_)
      congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [toCircle_ee, ee_star]
      congr 3
      simp only [ξ, gg]
      congr 3
      exact funext fun i => by rw [h3 i]
  choose cc hcc1 hcc2 using fun h : ZMod n => unphase (∑ x, f x * star (f (x+h)) * ee (-(x.val * ξ h)))
  let C : ZMod n → ℂ := fun h => if h ∈ S then cc h else 0
  have hC : ∀ h, ‖C h‖ ≤ 1 := by
    intro h; simp only [C]; split_ifs
    · exact hcc1 h
    · simp
  have hCS : ∀ h, C h ≠ 0 → h ∈ S := by
    intro h hh; by_contra hc; exact hh (by simp [C, hc])
  have hξ : ∀ p w : ZMod n, C (p-w) ≠ 0 → nu t w ≤ 1/8 → ξ (p-w) = ξ p - LL t b w := by
    intro p w hp hw
    have h1 := (hcorr' _ (hCS _ hp)).1
    simp only [ξ]
    unfold LL
    rw [add_sub_assoc, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have h2 : |sg (t i) w| ≤ 1/8 := (le_nu t w (some i)).trans hw
    have h3 : gg i p = gg i (p-w) + sg (t i) w := by
      obtain ⟨z, hz⟩ := t_add (ht i) (p-w) w
      rw [sub_add_cancel] at hz
      refine fr_unique (z + round (((((p-w).val:ℕ):ℝ)-u.val)*t i-c i) + round (t i * w.val)) ?_ ?_
      · simp only [gg]; unfold sg fr; push_cast; linarith
      · have := abs_add_le (gg i (p-w)) (sg (t i) w); have := h1 i; linarith
    rw [h3]; ring
  have hk : exp (-y) * exp (-y) * ((Fintype.card (ZMod n) : ℕ) : ℝ)^2 ≤
      ‖∑ x, ∑ z, f x * (star (f z) * C (z-x) * ee (-((x.val:ℝ) * ξ (z-x))))‖ := by
    have e1 : ∑ x, ∑ z, f x * (star (f z) * C (z-x) * ee (-((x.val:ℝ) * ξ (z-x)))) =
        ∑ h ∈ S, ((‖∑ x, f x * star (f (x+h)) * ee (-(x.val * ξ h))‖ : ℝ) : ℂ) := by
      have : ∀ x, ∑ z, f x * (star (f z) * C (z-x) * ee (-((x.val:ℝ) * ξ (z-x)))) =
          ∑ h, f x * (star (f (x+h)) * C h * ee (-((x.val:ℝ) * ξ h))) := by
        intro x
        refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun h => ?_).symm
        simp
      simp_rw [this]
      rw [sum_comm]
      have e2 : ∀ h, ∑ x, f x * (star (f (x+h)) * C h * ee (-((x.val:ℝ) * ξ h))) =
        if h ∈ S then ((‖∑ x, f x * star (f (x+h)) * ee (-(x.val * ξ h))‖ : ℝ) : ℂ) else 0 := by
        intro h
        by_cases hh : h ∈ S
        · rw [if_pos hh, ← hcc2 h, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          simp only [C, if_pos hh]; ring
        · rw [if_neg hh]
          simp [C, hh]
      simp_rw [e2]
      rw [sum_ite_mem, univ_inter]
    rw [e1, ← Complex.ofReal_sum, Complex.norm_real, ZMod.card]
    refine le_trans ?_ (le_abs_self _)
    calc exp (-y) * exp (-y) * ((n:ℕ):ℝ)^2 = (exp (-y) * (n:ℕ)) * (exp (-y) * (n:ℕ)) := by ring
      _ ≤ #S * (exp (-y) * (n:ℕ)) := by gcongr
      _ ≤ _ := by
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun h hh => (hcorr' h hh).2
  obtain ⟨N, R, hN, hbad, hηR, pe, pf, pm⟩ := params y hy r hr (n:ℕ) hn
  have hN32 : 32 ≤ (N:ℝ) := by linarith
  have hN0 : 0 < N := by
    have : (0:ℝ) < N := by linarith
    exact_mod_cast this
  have hN0' : (0:ℝ) < N := by linarith
  set k := exp (-y) * exp (-y) with hkdef
  have kpos : 0 < k := by positivity
  have k1 : k ≤ 1 := by
    have : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have := exp_pos (-y)
    rw [hkdef]; nlinarith
  have hbad1 : (#(univ \ good n (2/N)) : ℝ) ≤ k^2/4 * ((Fintype.card (ZMod n) : ℕ) : ℝ) := by
    rw [ZMod.card]
    exact (good_bad (by positivity)).trans hbad
  have hbad2 : (#(univ \ good n (2/N)) : ℝ) ≤ k/4 * ((Fintype.card (ZMod n) : ℕ) : ℝ) := by
    refine hbad1.trans ?_
    gcongr
    nlinarith
  have hloc := loc ht b
  have hV := V_ge ht N hN0
  set V := ∑ p : ZMod n, vv (nu t) (N:ℝ) p with hVdef
  have hV0 : 0 < V := by
    by_contra hc; push Not at hc
    have : 2 * (2*(N:ℝ))^(r+1) * V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  have hf2 : ∀ x, ‖star (f x)‖ ≤ 1 := fun x => by rw [norm_star]; exact hf x
  have hval : ∀ s ∈ good n (2/(N:ℝ)), ∀ w : ZMod n, nu t w ≤ 2/(N:ℝ) → ((s+w).val : ℝ) = s.val + PP w :=
    fun s hs w hw => good_val s hs w hw
  obtain ⟨A, B, hA, hB, hAB⟩ := first hloc hN32 f (fun x => star (f x)) C hf hf2 hC ξ (fun x => (x.val:ℝ)) (good n (2/N)) (2/N) k kpos hξ hval le_rfl hk hbad1 V hVdef hV0
  obtain ⟨D, hDν, hDc, hDh⟩ := sym hloc hN32 A B hA hB V (k^2/2) hVdef hV0 (by positivity) hAB
  have h2N : 2/(N:ℝ) ≤ 1/32 := by rw [div_le_div_iff₀ hN0' (by norm_num)]; linarith
  have hD : ∀ d ∈ D, nu t d ≤ 1/32 := fun d hd => (hDν d hd).trans h2N
  have hD0 : 0 < #D := by
    have : (0:ℝ) < #D := lt_of_lt_of_le (by positivity) hDc
    exact_mod_cast this
  have hW := win_sum ht R
  set W := ∑ p : ZMod n, win t R p with hWdef
  have hW0 : 0 < W := by
    by_contra hc; push Not at hc
    have : 2^((r+1)*(2*R+5)) * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  obtain ⟨x0, hx0, ξ0, ψ, hmain⟩ := second hloc f (fun x => star (f x)) C hf hf2 hC ξ (fun x => (x.val:ℝ)) (good n (2/N)) (2/N) k kpos hξ hval hk hbad2
    D hD (fun d hd d' hd' e => dbl_inj (hD d hd) (hD d' hd') e) hD0 (win t R) (win_nn t R)
    (fun p hp => ⟨((win_supp hp).trans hηR).trans h2N, (win_supp hp).trans hηR⟩) W hWdef hW0
    (fun p hp d hd => by
      refine pe V _ hV0 hV ((hDh d hd p (((win_supp hp).trans hηR).trans h2N)).trans ?_)
      rw [ZMod.card]
      gcongr
      exact win_supp hp)
  obtain ⟨m, τ, γ, μ, ν, κ, α, β, hm, hsum⟩ := pack ht b f R (2/N) hηR x0 hx0 ξ0 ψ
  refine ⟨m, τ, γ, μ, ν, κ, α, β, ?_, ?_⟩
  · rw [hm]; exact pm
  · rw [Finset.expect_eq_sum_div_card, norm_div, ← hsum]
    simp only [card_univ, ZMod.card, Complex.norm_natCast]
    rw [ZMod.card] at hmain
    exact pf V W #D _ hV0 hW0 hV hW hDc hmain

end Child1

namespace Child2

-- Own proof (port-s34): a localised bracket-quadratic phase of rank m is, up to four shifts of the phase, a scalar
-- chart with m slots of weight one and one slot of weight two. The cosine bump and the four-shift identity follow
-- our own s33 library (b0, char_patch).

namespace OMA.S36
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

/-- the top bump: positive part of a cosine, cut at a quarter (b0 of s33/own/common.lean in one variable) -/
noncomputable def bc (t : ℝ) : ℝ := Real.cos (2 * π * max (-(1/4)) (min (1/4) t))

lemma bc_mem (t : ℝ) : bc t ∈ Icc (0:ℝ) 1 := by
  refine ⟨?_, Real.cos_le_one _⟩
  apply Real.cos_nonneg_of_mem_Icc
  have h1 : -(1/4:ℝ) ≤ max (-(1/4)) (min (1/4) t) := le_max_left _ _
  have h2 : max (-(1/4)) (min (1/4) t) ≤ 1/4 := max_le (by norm_num) (min_le_left _ _)
  constructor <;> nlinarith [Real.pi_pos]

lemma bc_supp (t : ℝ) (h : bc t ≠ 0) : |t| ≤ 1/4 := by
  by_contra hc
  apply h
  rw [not_le, lt_abs] at hc
  unfold bc
  rcases hc with hc | hc
  · rw [min_eq_left hc.le, max_eq_right (by norm_num)]
    rw [show 2 * π * (1/4) = π / 2 by ring]
    exact Real.cos_pi_div_two
  · have hc' : t < -(1/4) := by linarith
    rw [min_eq_right (by linarith), max_eq_left hc'.le]
    rw [show 2 * π * -(1/4) = -(π / 2) by ring, Real.cos_neg]
    exact Real.cos_pi_div_two

lemma bc_in (t : ℝ) (h : |t| ≤ 1/4) : bc t = Real.cos (2 * π * t) := by
  unfold bc
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

lemma bc_lip (s t : ℝ) : |bc s - bc t| ≤ 7 * |s - t| := by
  unfold bc
  have h3 := Real.abs_cos_sub_cos_le (2 * π * max (-(1/4)) (min (1/4) s))
    (2 * π * max (-(1/4)) (min (1/4) t))
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h3
  have h4 : (2:ℝ) * π ≤ 7 := by nlinarith [Real.pi_lt_d2]
  have h5 : |max (-(1/4:ℝ)) (min (1/4) s) - max (-(1/4)) (min (1/4) t)| ≤ |s - t| := by
    have hm := abs_min_sub_min_le_max (1/4:ℝ) s (1/4) t
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hm
    rw [max_comm (-(1/4:ℝ)), max_comm (-(1/4:ℝ))]
    exact (abs_max_sub_max_le_abs _ _ _).trans hm
  have h6 : (0:ℝ) ≤ |s - t| := abs_nonneg _
  calc _ ≤ _ := h3
    _ ≤ 2 * π * |s - t| := by gcongr
    _ ≤ 7 * |s - t| := by gcongr

lemma int_eq_round (z : ℤ) (t : ℝ) (h : |(z : ℝ) - t| ≤ 1/4) : z = round t := by
  have h2 := abs_sub_round t
  have h3 : |((z - round t : ℤ) : ℝ)| < 1 := by
    push_cast
    calc |(z : ℝ) - round t| = |((z : ℝ) - t) + (t - round t)| := by ring_nf
      _ ≤ |(z : ℝ) - t| + |t - round t| := abs_add_le _ _
      _ < 1 := by linarith
  have h4 : |z - round t| < 1 := by exact_mod_cast h3
  have h5 := Int.abs_lt_one_iff.mp h4
  omega

lemma bc_round (t : ℝ) : bc ((round t : ℝ) - t) = max (Real.cos (2 * π * t)) 0 := by
  have hs := abs_sub_round t
  have hcos : Real.cos (2 * π * ((round t : ℝ) - t)) = Real.cos (2 * π * t) := by
    rw [show 2 * π * ((round t : ℝ) - t) = (round t : ℝ) * (2 * π) - 2 * π * t by ring,
      Real.cos_int_mul_two_pi_sub]
  by_cases h : |(round t : ℝ) - t| ≤ 1/4
  · rw [bc_in _ h, hcos, max_eq_left]
    rw [← hcos]
    apply Real.cos_nonneg_of_mem_Icc
    rw [abs_le] at h
    constructor <;> nlinarith [Real.pi_pos]
  · have hz : bc ((round t : ℝ) - t) = 0 := by
      by_contra hne
      exact h (bc_supp _ hne)
    rw [hz, max_eq_right]
    rw [← hcos, ← Real.cos_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    rw [abs_sub_comm] at hs
    apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith [Real.pi_pos]

/-- the tent window -/
noncomputable def tent (v : ℝ) : ℝ := max 0 (1 - 8 * |v|)

lemma tent_mem (v : ℝ) : tent v ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (by have := abs_nonneg v; linarith)⟩

lemma tent_supp (v : ℝ) (h : tent v ≠ 0) : |v| ≤ 1/4 := by
  by_contra hc
  apply h
  rw [not_le] at hc
  unfold tent
  exact max_eq_left (by linarith)

lemma tent_lip (s t : ℝ) : |tent s - tent t| ≤ 8 * |s - t| := by
  unfold tent
  have h1 := abs_max_sub_max_le_abs (1 - 8 * |s|) (1 - 8 * |t|) 0
  rw [max_comm 0, max_comm 0]
  refine h1.trans ?_
  have h2 := abs_abs_sub_abs_le s t
  rw [show 1 - 8 * |s| - (1 - 8 * |t|) = -(8 * (|s| - |t|)) by ring, abs_neg, abs_mul]
  norm_num
  exact h2

lemma prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hA : ∏ j ∈ s, a j ∈ Icc (0:ℝ) 1 :=
      ⟨Finset.prod_nonneg fun j _ => (ha j).1, Finset.prod_le_one (fun j _ => (ha j).1) fun j _ => (ha j).2⟩
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |a i - b i| * |∏ j ∈ s, a j| ≤ |a i - b i| := by
      rw [abs_of_nonneg hA.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hA.2
    have h2 : |b i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
      rw [abs_of_nonneg (hb i).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb i).2
    linarith

/-- phase to four bumps (the device of char_patch, for an arbitrary real weight and phase) -/
lemma phase_patch {ι : Type*} [Fintype ι] (f : ι → ℂ) (W θ : ι → ℝ) :
    ∃ s : ℝ, ‖𝔼 x, f x * star (((W x : ℝ) : ℂ) * Complex.exp ((2 * π * θ x : ℝ) * Complex.I))‖ ≤
      4 * ‖𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + s))) 0 : ℝ) : ℂ))‖ := by
  by_contra hcon
  push Not at hcon
  have h0 := hcon 0
  have h1 := hcon (1/2)
  have h2 := hcon (-(1/4))
  have h3 := hcon (1/4)
  have key : 𝔼 x, f x * star (((W x : ℝ) : ℂ) * Complex.exp ((2 * π * θ x : ℝ) * Complex.I)) =
      (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + 0))) 0 : ℝ) : ℂ)))
      - (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + 1/2))) 0 : ℝ) : ℂ)))
      - Complex.I * ((𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + -(1/4)))) 0 : ℝ) : ℂ)))
      - (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + 1/4))) 0 : ℝ) : ℂ)))) := by
    rw [← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib, Finset.mul_expect,
      ← Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl
    intro x _
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have e0 : Real.cos (2 * π * (θ x + 0)) = Real.cos (2 * π * θ x) := by rw [add_zero]
    have e1 : Real.cos (2 * π * (θ x + 1/2)) = - Real.cos (2 * π * θ x) := by
      rw [show 2 * π * (θ x + 1/2) = 2 * π * θ x + π by ring]; exact Real.cos_add_pi _
    have e2 : Real.cos (2 * π * (θ x + -(1/4))) = Real.sin (2 * π * θ x) := by
      rw [show 2 * π * (θ x + -(1/4)) = 2 * π * θ x - π / 2 by ring, Real.cos_sub_pi_div_two]
    have e3 : Real.cos (2 * π * (θ x + 1/4)) = - Real.sin (2 * π * θ x) := by
      rw [show 2 * π * (θ x + 1/4) = 2 * π * θ x + π / 2 by ring]; exact Real.cos_add_pi_div_two _
    rw [e0, e1, e2, e3]
    have m1 := max_zero_sub_eq_self (Real.cos (2 * π * θ x))
    have m2 := max_zero_sub_eq_self (Real.sin (2 * π * θ x))
    have m1' : ((Real.cos (2 * π * θ x) : ℝ) : ℂ) = ((max (Real.cos (2 * π * θ x)) 0 : ℝ) : ℂ) -
        ((max (-Real.cos (2 * π * θ x)) 0 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, m1]
    have m2' : ((Real.sin (2 * π * θ x) : ℝ) : ℂ) = ((max (Real.sin (2 * π * θ x)) 0 : ℝ) : ℂ) -
        ((max (-Real.sin (2 * π * θ x)) 0 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, m2]
    rw [m1', m2']
    push_cast
    ring
  rw [key] at h0 h1 h2 h3
  generalize (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + 0))) 0 : ℝ) : ℂ))) = E0 at h0 h1 h2 h3
  generalize (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + 1/2))) 0 : ℝ) : ℂ))) = E1 at h0 h1 h2 h3
  generalize (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + -(1/4)))) 0 : ℝ) : ℂ))) = E2 at h0 h1 h2 h3
  generalize (𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + 1/4))) 0 : ℝ) : ℂ))) = E3 at h0 h1 h2 h3
  have a1 := norm_sub_le (E0 - E1) (Complex.I * (E2 - E3))
  have a2 := norm_sub_le E0 E1
  have a3 : ‖Complex.I * (E2 - E3)‖ = ‖E2 - E3‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have a4 := norm_sub_le E2 E3
  linarith

end OMA.S36

namespace OMA.S36
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

noncomputable def bump (m : ℕ) (v : Fin (m + 1) → ℝ) : ℝ :=
  (∏ i : Fin m, tent (v i.castSucc)) * bc (v (Fin.last m))

lemma bump_mem (m : ℕ) (v : Fin (m + 1) → ℝ) : bump m v ∈ Icc (0:ℝ) 1 := by
  have hA : ∏ i : Fin m, tent (v i.castSucc) ∈ Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg fun j _ => (tent_mem _).1,
      Finset.prod_le_one (fun j _ => (tent_mem _).1) fun j _ => (tent_mem _).2⟩
  have hB := bc_mem (v (Fin.last m))
  exact ⟨mul_nonneg hA.1 hB.1, mul_le_one₀ hA.2 hB.1 hB.2⟩

lemma bump_supp (m : ℕ) (v : Fin (m + 1) → ℝ) (h : bump m v ≠ 0) : ∀ i, |v i| ≤ 1/4 := by
  unfold bump at h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact bc_supp _ h2
  · exact tent_supp _ (Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_univ j))

lemma bump_lip (m : ℕ) : LipschitzWith ((8 * m + 7 : ℕ) : ℝ≥0) (bump m) := by
  apply LipschitzWith.of_dist_le_mul
  intro v v'
  rw [Real.dist_eq]
  unfold bump
  have hA : ∏ i : Fin m, tent (v i.castSucc) ∈ Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg fun j _ => (tent_mem _).1,
      Finset.prod_le_one (fun j _ => (tent_mem _).1) fun j _ => (tent_mem _).2⟩
  have hB := bc_mem (v' (Fin.last m))
  have hd : ∀ i, |v i - v' i| ≤ dist v v' := fun i => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist v v' i
  have h1 := prod_sub_prod_le Finset.univ (fun i : Fin m => tent (v i.castSucc))
    (fun i : Fin m => tent (v' i.castSucc)) (fun _ => tent_mem _) (fun _ => tent_mem _)
  have h2 : ∑ i : Fin m, |tent (v i.castSucc) - tent (v' i.castSucc)| ≤ ∑ _i : Fin m, 8 * dist v v' :=
    Finset.sum_le_sum fun i _ => (tent_lip _ _).trans (by have := hd i.castSucc; linarith)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 := (bc_lip (v (Fin.last m)) (v' (Fin.last m))).trans
    (by have := hd (Fin.last m); linarith : 7 * |v (Fin.last m) - v' (Fin.last m)| ≤ 7 * dist v v')
  have e : (∏ i : Fin m, tent (v i.castSucc)) * bc (v (Fin.last m)) -
      (∏ i : Fin m, tent (v' i.castSucc)) * bc (v' (Fin.last m)) =
      (∏ i : Fin m, tent (v i.castSucc)) * (bc (v (Fin.last m)) - bc (v' (Fin.last m))) +
      (∏ i : Fin m, tent (v i.castSucc) - ∏ i : Fin m, tent (v' i.castSucc)) * bc (v' (Fin.last m)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hA.1, abs_of_nonneg hB.1]
  have h4 : (∏ i : Fin m, tent (v i.castSucc)) * |bc (v (Fin.last m)) - bc (v' (Fin.last m))| ≤
      |bc (v (Fin.last m)) - bc (v' (Fin.last m))| := mul_le_of_le_one_left (abs_nonneg _) hA.2
  have h5 : |∏ i : Fin m, tent (v i.castSucc) - ∏ i : Fin m, tent (v' i.castSucc)| * bc (v' (Fin.last m)) ≤
      |∏ i : Fin m, tent (v i.castSucc) - ∏ i : Fin m, tent (v' i.castSucc)| :=
    mul_le_of_le_one_right (abs_nonneg _) hB.2
  push_cast
  linarith

lemma mem_C {σ : Type*} (ω : σ → ℕ) (c : ℝ) (k : ℕ) :
    (C c : MvPolynomial σ ℝ) ∈ restrictSupport ℝ {mon | Finsupp.weight ω mon ≤ k} := by
  rw [MvPolynomial.mem_restrictSupport_iff]
  intro mon hm
  have hm' : mon ∈ (C c : MvPolynomial σ ℝ).support := hm
  have h0 := MvPolynomial.support_monomial_subset hm'
  rw [Finset.mem_singleton] at h0
  subst h0
  simp

lemma mem_CX {σ : Type*} (ω : σ → ℕ) (c : ℝ) (p : σ) (k : ℕ) (h : ω p ≤ k) :
    (C c * X p : MvPolynomial σ ℝ) ∈ restrictSupport ℝ {mon | Finsupp.weight ω mon ≤ k} := by
  rw [C_mul_X_eq_monomial, MvPolynomial.mem_restrictSupport_iff]
  intro mon hm
  have hm' : mon ∈ (monomial (Finsupp.single p 1) c : MvPolynomial σ ℝ).support := hm
  have h0 := MvPolynomial.support_monomial_subset hm'
  rw [Finset.mem_singleton] at h0
  subst h0
  simpa [Finsupp.weight_single] using h

lemma mem_CXX {σ : Type*} (ω : σ → ℕ) (c : ℝ) (p q : σ) (k : ℕ) (h : ω p + ω q ≤ k) :
    (C c * X p * X q : MvPolynomial σ ℝ) ∈ restrictSupport ℝ {mon | Finsupp.weight ω mon ≤ k} := by
  have e : (C c * X p * X q : MvPolynomial σ ℝ) =
      monomial (Finsupp.single p 1 + Finsupp.single q 1) c := by
    rw [C_mul_X_eq_monomial, X, monomial_mul, mul_one]
  rw [e, MvPolynomial.mem_restrictSupport_iff]
  intro mon hm
  have hm' : mon ∈ (monomial (Finsupp.single p 1 + Finsupp.single q 1) c : MvPolynomial σ ℝ).support := hm
  have h0 := MvPolynomial.support_monomial_subset hm'
  rw [Finset.mem_singleton] at h0
  subst h0
  simpa [Finsupp.weight_single] using h

noncomputable def Ptop (m : ℕ) (μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β s : ℝ) :
    MvPolynomial (Unit ⊕ Fin m) ℝ :=
  C α * X (Sum.inl ()) * X (Sum.inl ()) + C β * X (Sum.inl ()) +
    ∑ j, (C (μ j) * X (Sum.inl ()) * X (Sum.inr j) + C (ν j) * X (Sum.inr j)) +
    ∑ j, ∑ k, C (κ j k) * X (Sum.inr j) * X (Sum.inr k) + C s

lemma aeval_Ptop (m : ℕ) (μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β s x : ℝ) (zz : Fin m → ℝ) :
    aeval (Sum.elim (fun _ : Unit => x) zz) (Ptop m μ ν κ α β s) =
      α * x ^ 2 + β * x + ∑ j, (μ j * x + ν j) * zz j + ∑ j, ∑ k, κ j k * zz j * zz k + s := by
  simp only [Ptop, map_add, map_mul, map_sum, aeval_C, aeval_X, Sum.elim_inl, Sum.elim_inr]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  congr 1
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

noncomputable def Pfam (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β s : ℝ) :
    (i : Fin (m + 1)) → MvPolynomial (Unit ⊕ Fin i) ℝ :=
  Fin.lastCases (motive := fun i => MvPolynomial (Unit ⊕ Fin i) ℝ) (Ptop m μ ν κ α β s)
    (fun j => C (τ j) * X (Sum.inl ()) - C (γ j))

def wt (m : ℕ) (i : Fin (m + 1)) : ℕ := if i.val < m then 1 else 2

end OMA.S36

namespace OMA.S36
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

lemma wt_cast (m : ℕ) (k : Fin (m + 1)) (h : k.val < m) : wt m k = 1 := by
  unfold wt; rw [if_pos h]

lemma wt_last (m : ℕ) : wt m (Fin.last m) = 2 := by
  unfold wt; rw [if_neg (by simp)]

lemma chart_ok (n : ℕ+) (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β s y : ℝ)
    (hm : (m:ℝ) ≤ y) :
    ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 2) ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ 9*y+9 ∧
    ∀ u : ZMod n, ((((∏ i, max 0 (1-8*|τ i*u.val-γ i-round (τ i*u.val-γ i)|)) *
      max (Real.cos (2 * π * ((α*u.val^2+β*u.val+∑ i, (μ i*u.val+ν i)*round (τ i*u.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*u.val-γ i)*round (τ j*u.val-γ j)) + s))) 0 : ℝ)) : ℂ) =
      ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ) := by
  refine ⟨m + 1, wt m, Pfam m τ γ μ ν κ α β s, bump m, ((8 * m + 7 : ℕ) : ℝ≥0), ?_, ?_, ?_,
    bump_mem m, bump_supp m, bump_lip m, ?_, ?_⟩
  · intro i j hij
    unfold wt
    split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; have : i.val ≤ j.val := hij; omega) | norm_num
  · intro i
    unfold wt
    split_ifs <;> simp
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [wt_last]
      have hω : ∀ j : Fin m, (Sum.elim (1 : Unit → ℕ)
          (fun j : Fin (Fin.last m).val => wt m (j.castLE (Fin.last m).isLt.le))) (Sum.inr j) = 1 := by
        intro j
        exact wt_cast m _ j.isLt
      have hPf : Pfam m τ γ μ ν κ α β s (Fin.last m) = Ptop m μ ν κ α β s := by
        unfold Pfam; rw [Fin.lastCases_last]
      rw [hPf]
      unfold Ptop
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_
      · exact mem_CXX _ _ _ _ _ (by simp)
      · exact mem_CX _ _ _ _ (by simp)
      · refine Submodule.sum_mem _ fun j _ => Submodule.add_mem _ ?_ ?_
        · exact mem_CXX _ _ _ _ _ (by rw [hω j]; simp)
        · exact mem_CX _ _ _ _ (by rw [hω j]; norm_num)
      · refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
        exact mem_CXX _ _ _ _ _ (by rw [hω j, hω k])
      · exact mem_C _ _ _
    · rw [wt_cast m _ (by simp)]
      have hPf : Pfam m τ γ μ ν κ α β s j.castSucc = C (τ j) * X (Sum.inl ()) - C (γ j) := by
        unfold Pfam; rw [Fin.lastCases_castSucc]
      rw [hPf]
      exact Submodule.sub_mem _ (mem_CX _ _ _ _ (by simp)) (mem_C _ _ _)
  · have h1 : Real.log (2 + (((8 * m + 7 : ℕ) : ℝ≥0) : ℝ)) ≤ 8 * m + 8 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 + (((8 * m + 7 : ℕ) : ℝ≥0) : ℝ) by positivity)
      push_cast at this ⊢
      linarith
    push_cast at h1 ⊢
    linarith
  · intro u
    congr 1
    set x : ℝ := (u.val : ℝ) with hx
    set T : ℝ := α * x ^ 2 + β * x + ∑ j, (μ j * x + ν j) * (round (τ j * x - γ j) : ℝ) +
      ∑ j, ∑ k, κ j k * (round (τ j * x - γ j) : ℝ) * (round (τ k * x - γ k) : ℝ) + s with hT
    have hb : ∀ z : Fin (m + 1) → ℤ,
        bump m (fun i => (z i : ℝ) - aeval (Sum.elim (fun _ => x)
          (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (Pfam m τ γ μ ν κ α β s i)) =
        (∏ j : Fin m, tent ((z j.castSucc : ℝ) - (τ j * x - γ j))) *
          bc ((z (Fin.last m) : ℝ) - (α * x ^ 2 + β * x + ∑ j, (μ j * x + ν j) * (z j.castSucc : ℝ) +
            ∑ j, ∑ k, κ j k * (z j.castSucc : ℝ) * (z k.castSucc : ℝ) + s)) := by
      intro z
      unfold bump
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        congr 1
        have hPf : Pfam m τ γ μ ν κ α β s j.castSucc = C (τ j) * X (Sum.inl ()) - C (γ j) := by
          unfold Pfam; rw [Fin.lastCases_castSucc]
        dsimp only
        rw [hPf]
        simp
      · congr 1
        have hPf : Pfam m τ γ μ ν κ α β s (Fin.last m) = Ptop m μ ν κ α β s := by
          unfold Pfam; rw [Fin.lastCases_last]
        dsimp only
        rw [hPf]
        congr 1
        exact aeval_Ptop m μ ν κ α β s x (fun j : Fin m => (z j.castSucc : ℝ))
    let zs : Fin (m + 1) → ℤ := Fin.lastCases (round T) (fun j => round (τ j * x - γ j))
    have hzs1 : ∀ j : Fin m, zs j.castSucc = round (τ j * x - γ j) := fun j => by
      simp only [zs, Fin.lastCases_castSucc]
    have hzs2 : zs (Fin.last m) = round T := by simp only [zs, Fin.lastCases_last]
    rw [tsum_eq_single zs]
    · rw [hb zs, hzs2]
      simp only [hzs1]
      rw [← hT, bc_round T]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      unfold tent
      rw [abs_sub_comm]
    · intro z hz
      by_contra hne
      rw [hb z] at hne
      have h1 := left_ne_zero_of_mul hne
      have h2 := right_ne_zero_of_mul hne
      have hz1 : ∀ j : Fin m, z j.castSucc = round (τ j * x - γ j) := fun j =>
        int_eq_round _ _ (tent_supp _ (Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_univ j)))
      simp only [hz1] at h2
      rw [← hT] at h2
      have hz2 : z (Fin.last m) = round T := int_eq_round _ _ (bc_supp _ h2)
      apply hz
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hz2, hzs2]
      · rw [hz1, hzs1]

end OMA.S36

theorem child2_solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n y f m τ γ μ ν κ α β hm hΨ
  obtain ⟨s, hs⟩ := OMA.S36.phase_patch f
    (fun x : ZMod n => ∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|))
    (fun x : ZMod n => α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j))
  have h1 := le_trans hΨ hs
  have hy : (0:ℝ) ≤ y := le_trans (Nat.cast_nonneg m) hm
  have h4 : 4 * Real.exp (-(9*y+9)) ≤ Real.exp (-y) := by
    have e : Real.exp (-y) = Real.exp (8*y+9) * Real.exp (-(9*y+9)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have h5 : (4:ℝ) ≤ Real.exp (8*y+9) := by
      have := Real.add_one_le_exp (8*y+9)
      linarith
    exact mul_le_mul_of_nonneg_right h5 (Real.exp_nonneg _)
  refine ⟨_, OMA.S36.chart_ok n m τ γ μ ν κ α β s y hm, ?_⟩
  linarith

end Child2


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.main
    Child1.child1_solution Child2.child2_solution
