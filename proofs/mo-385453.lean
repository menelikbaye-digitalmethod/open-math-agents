import OMAStatements.S_mo_385453
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace OMA.P_mo_385453

open OMA.S_mo_385453

/-! ### Section 1: Basic Graph Lemmas, Discrete Maximum Principle, Existence & Uniqueness -/

private lemma degree_pos_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (u : V) :
    0 < G.degree u := by
  have hex : ∃ v : V, v ≠ u := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card V ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      rw [hall a, hall b]
    omega
  obtain ⟨v, hvu⟩ := hex
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact absurd rfl hvu
  | @cons _ w _ hadj _ =>
    rw [SimpleGraph.degree, Finset.card_pos]
    exact ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr hadj⟩

private lemma walkGenerator_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V × V → ℝ) (p : V × V) :
    walkGenerator G (fun q => f q + g q) p = walkGenerator G f p + walkGenerator G g p := by
  unfold walkGenerator
  have h1 : (∑ w ∈ G.neighborFinset p.1, (f (w, p.2) + g (w, p.2) - (f p + g p))) =
      (∑ w ∈ G.neighborFinset p.1, (f (w, p.2) - f p)) +
      (∑ w ∈ G.neighborFinset p.1, (g (w, p.2) - g p)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  have h2 : (∑ w ∈ G.neighborFinset p.2, (f (p.1, w) + g (p.1, w) - (f p + g p))) =
      (∑ w ∈ G.neighborFinset p.2, (f (p.1, w) - f p)) +
      (∑ w ∈ G.neighborFinset p.2, (g (p.1, w) - g p)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [h1, h2]
  ring

private lemma walkGenerator_smul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (f : V × V → ℝ) (p : V × V) :
    walkGenerator G (fun q => c * f q) p = c * walkGenerator G f p := by
  unfold walkGenerator
  have h1 : (∑ w ∈ G.neighborFinset p.1, (c * f (w, p.2) - c * f p)) =
      c * ∑ w ∈ G.neighborFinset p.1, (f (w, p.2) - f p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  have h2 : (∑ w ∈ G.neighborFinset p.2, (c * f (p.1, w) - c * f p)) =
      c * ∑ w ∈ G.neighborFinset p.2, (f (p.1, w) - f p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [h1, h2]
  ring

private lemma walkGenerator_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V × V → ℝ) (p : V × V) :
    walkGenerator G (fun q => f q - g q) p = walkGenerator G f p - walkGenerator G g p := by
  have h : (fun q => f q - g q) = fun q => f q + (-1 : ℝ) * g q := by ext q; ring
  rw [h, walkGenerator_add, walkGenerator_smul]
  ring

private lemma walkGenerator_swap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V × V → ℝ) (u v : V) :
    walkGenerator G (fun q => f (q.2, q.1)) (u, v) = walkGenerator G f (v, u) := by
  unfold walkGenerator
  simp only [add_comm]

/-- Discrete Maximum Principle for `walkGenerator G`. -/
private lemma max_principle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (f : V × V → ℝ) (hdiag : ∀ u : V, f (u, u) ≤ 0)
    (hgen : ∀ u v : V, u ≠ v → 0 ≤ walkGenerator G f (u, v)) :
    ∀ u v : V, f (u, v) ≤ 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p₀, _, hp₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V)) f
    Finset.univ_nonempty
  set M := f p₀
  have hleM : ∀ q : V × V, f q ≤ M := fun q => hp₀_max q (Finset.mem_univ q)
  have hM_le : M ≤ 0 := by
    by_contra hM_pos
    push Not at hM_pos
    have hstep : ∀ u v w : V, f (u, v) = M → G.Adj u w → f (w, v) = M := by
      intro u v w huv hadj
      have huv_ne : u ≠ v := by
        intro heq; subst heq; linarith [hdiag u]
      have hL := hgen u v huv_ne
      unfold walkGenerator at hL
      have hdu : (0 : ℝ) < (G.degree u : ℝ) := by exact_mod_cast degree_pos_of_connected hconn hcard u
      have hdv : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast degree_pos_of_connected hconn hcard v
      have hs1_le : ∑ w' ∈ G.neighborFinset u, (f (w', v) - f (u, v)) ≤ 0 :=
        Finset.sum_nonpos fun w' _ => by linarith [hleM (w', v)]
      have hs2_le : ∑ w' ∈ G.neighborFinset v, (f (u, w') - f (u, v)) ≤ 0 :=
        Finset.sum_nonpos fun w' _ => by linarith [hleM (u, w')]
      have ht1_le : (1 / (G.degree u : ℝ)) * ∑ w' ∈ G.neighborFinset u, (f (w', v) - f (u, v)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hs1_le
      have ht2_le : (1 / (G.degree v : ℝ)) * ∑ w' ∈ G.neighborFinset v, (f (u, w') - f (u, v)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hs2_le
      have ht1_eq : (1 / (G.degree u : ℝ)) * ∑ w' ∈ G.neighborFinset u, (f (w', v) - f (u, v)) = 0 := by
        linarith
      have hs1_eq : ∑ w' ∈ G.neighborFinset u, (f (w', v) - f (u, v)) = 0 := by
        rcases mul_eq_zero.mp ht1_eq with h0 | h0
        · exact absurd h0 (ne_of_gt (one_div_pos.mpr hdu))
        · exact h0
      have hall0 : ∀ w' ∈ G.neighborFinset u, f (w', v) - f (u, v) = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonpos
          (fun w' _ => show f (w', v) - f (u, v) ≤ 0 by linarith [hleM (w', v)])).mp hs1_eq
        exact this
      have hw_mem : w ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u w).mpr hadj
      linarith [hall0 w hw_mem]
    have hwalk : ∀ {u v : V}, G.Walk u v → f (u, v) = M → f (v, v) = M := by
      intro u v p
      induction p with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro ha
        exact ih (hstep a c b ha hab)
    obtain ⟨p⟩ := hconn p₀.1 p₀.2
    have hdiag_eq : f (p₀.2, p₀.2) = M := hwalk p rfl
    linarith [hdiag p₀.2]
  intro u v
  exact le_trans (hleM (u, v)) hM_le

private lemma meetingTime_unique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h₁ h₂ : V × V → ℝ} (hh₁ : IsMeetingTime G h₁) (hh₂ : IsMeetingTime G h₂) :
    h₁ = h₂ := by
  ext ⟨u, v⟩
  have hle1 : h₁ (u, v) - h₂ (u, v) ≤ 0 :=
    max_principle hconn hcard (fun q => h₁ q - h₂ q)
      (fun a => by rw [hh₁.1 a, hh₂.1 a]; ring_nf; exact le_rfl)
      (fun a b hab => by rw [walkGenerator_sub, hh₁.2 a b hab, hh₂.2 a b hab]; norm_num) u v
  have hle2 : h₂ (u, v) - h₁ (u, v) ≤ 0 :=
    max_principle hconn hcard (fun q => h₂ q - h₁ q)
      (fun a => by rw [hh₁.1 a, hh₂.1 a]; ring_nf; exact le_rfl)
      (fun a b hab => by rw [walkGenerator_sub, hh₁.2 a b hab, hh₂.2 a b hab]; norm_num) u v
  linarith

private lemma meetingTime_exists {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ h : V × V → ℝ, IsMeetingTime G h := by
  let Off := {p : V × V // p.1 ≠ p.2}
  let ext0 : (Off → ℝ) → (V × V → ℝ) := fun g p =>
    if h : p.1 ≠ p.2 then g ⟨p, h⟩ else 0
  have hext0_add : ∀ g₁ g₂ : Off → ℝ, ext0 (g₁ + g₂) = fun p => ext0 g₁ p + ext0 g₂ p := by
    intro g₁ g₂; ext p; dsimp only [ext0]; split_ifs <;> simp
  have hext0_smul : ∀ (c : ℝ) (g : Off → ℝ), ext0 (c • g) = fun p => c * ext0 g p := by
    intro c g; ext p; dsimp only [ext0]; split_ifs <;> simp
  let T : (Off → ℝ) →ₗ[ℝ] (Off → ℝ) :=
    { toFun := fun g p => walkGenerator G (ext0 g) p.val
      map_add' := fun g₁ g₂ => by
        ext p; simp only [Pi.add_apply, hext0_add, walkGenerator_add]
      map_smul' := fun c g => by
        ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hext0_smul,
          walkGenerator_smul] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have hle1 : ∀ u v : V, ext0 g (u, v) ≤ 0 :=
      max_principle hconn hcard (ext0 g)
        (fun u => by simp [ext0])
        (fun u v huv => by
          have := congr_fun hg ⟨(u, v), huv⟩
          dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
          linarith)
    have hle2 : ∀ u v : V, (-1 : ℝ) * ext0 g (u, v) ≤ 0 :=
      max_principle hconn hcard (fun q => (-1 : ℝ) * ext0 g q)
        (fun u => by simp [ext0])
        (fun u v huv => by
          rw [walkGenerator_smul]
          have := congr_fun hg ⟨(u, v), huv⟩
          dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
          linarith)
    ext ⟨⟨u, v⟩, huv⟩
    have h1 := hle1 u v
    have h2 := hle2 u v
    dsimp only [ext0] at h1 h2
    rw [dif_pos huv] at h1 h2
    simp only [Pi.zero_apply]
    linarith
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  obtain ⟨g, hg⟩ := hT_surj (fun _ => (-1 : ℝ))
  refine ⟨ext0 g, fun u => by simp [ext0], fun u v huv => ?_⟩
  have := congr_fun hg ⟨(u, v), huv⟩
  exact this

private lemma meetingTime_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h : V × V → ℝ} (hh : IsMeetingTime G h) (u v : V) :
    0 ≤ h (u, v) := by
  have hle := max_principle hconn hcard (fun q => (-1 : ℝ) * h q)
    (fun a => by rw [hh.1 a]; norm_num)
    (fun a b hab => by rw [walkGenerator_smul, hh.2 a b hab]; norm_num) u v
  linarith

private lemma meetingTime_symm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h : V × V → ℝ} (hh : IsMeetingTime G h) (u v : V) :
    h (u, v) = h (v, u) := by
  have hh' : IsMeetingTime G (fun q => h (q.2, q.1)) :=
    ⟨fun a => hh.1 a, fun a b hab => by rw [walkGenerator_swap, hh.2 b a hab.symm]⟩
  exact congr_fun (meetingTime_unique hconn hcard hh hh') (u, v)

private lemma lyapunov_upper_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h W : V × V → ℝ} (hh : IsMeetingTime G h)
    {c : ℝ} (hc : 0 < c)
    (hW_diag : ∀ u : V, 0 ≤ W (u, u))
    (hW_gen : ∀ u v : V, u ≠ v → walkGenerator G W (u, v) ≤ -c)
    (u v : V) :
    h (u, v) ≤ W (u, v) / c := by
  have hle := max_principle hconn hcard (fun q => h q - (1 / c) * W q)
    (fun a => by
      rw [hh.1 a]
      have : 0 ≤ (1 / c) * W (a, a) := mul_nonneg (by positivity) (hW_diag a)
      linarith)
    (fun a b hab => by
      rw [walkGenerator_sub, walkGenerator_smul, hh.2 a b hab]
      have hmul : (1 / c) * walkGenerator G W (a, b) ≤ (1 / c) * (-c) :=
        mul_le_mul_of_nonneg_left (hW_gen a b hab) (by positivity)
      have hc0 : (1 / c) * (-c) = -1 := by field_simp
      linarith) u v
  rw [one_div_mul_eq_div] at hle
  linarith

private lemma returnTime_ge_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h : V × V → ℝ} (hh : IsMeetingTime G h) (x : V) :
    1 ≤ returnTime G h x := by
  have hhalf : ∀ u v : V, u ≠ v → (1 / 2 : ℝ) ≤ h (u, v) := by
    intro u v huv
    have hL := hh.2 u v huv
    unfold walkGenerator at hL
    have hdu : (G.degree u : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (degree_pos_of_connected hconn hcard u))
    have hdv : (G.degree v : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (degree_pos_of_connected hconn hcard v))
    have hs1 : (1 / (G.degree u : ℝ)) * ∑ w ∈ G.neighborFinset u, (h (w, v) - h (u, v)) =
        (1 / (G.degree u : ℝ)) * (∑ w ∈ G.neighborFinset u, h (w, v)) - h (u, v) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
        nsmul_eq_mul, mul_sub]
      field_simp
    have hs2 : (1 / (G.degree v : ℝ)) * ∑ w ∈ G.neighborFinset v, (h (u, w) - h (u, v)) =
        (1 / (G.degree v : ℝ)) * (∑ w ∈ G.neighborFinset v, h (u, w)) - h (u, v) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
        nsmul_eq_mul, mul_sub]
      field_simp
    rw [hs1, hs2] at hL
    have hnn1 : 0 ≤ (1 / (G.degree u : ℝ)) * ∑ w ∈ G.neighborFinset u, h (w, v) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => meetingTime_nonneg hconn hcard hh w v)
    have hnn2 : 0 ≤ (1 / (G.degree v : ℝ)) * ∑ w ∈ G.neighborFinset v, h (u, w) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => meetingTime_nonneg hconn hcard hh u w)
    linarith
  unfold returnTime
  have hdx : (G.degree x : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (degree_pos_of_connected hconn hcard x))
  have hsum : (G.degree x : ℝ) * (1 / 2 : ℝ) ≤ ∑ y ∈ G.neighborFinset x, h (x, y) := by
    calc (G.degree x : ℝ) * (1 / 2 : ℝ)
        = ∑ _y ∈ G.neighborFinset x, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      _ ≤ ∑ y ∈ G.neighborFinset x, h (x, y) :=
          Finset.sum_le_sum fun y hy =>
            hhalf x y (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G x y).mp hy))
  have hmul : (1 / 2 : ℝ) ≤ (1 / (G.degree x : ℝ)) * ∑ y ∈ G.neighborFinset x, h (x, y) := by
    calc (1 / 2 : ℝ) = (1 / (G.degree x : ℝ)) * ((G.degree x : ℝ) * (1 / 2 : ℝ)) := by field_simp
      _ ≤ (1 / (G.degree x : ℝ)) * ∑ y ∈ G.neighborFinset x, h (x, y) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  linarith

/-! ### Section 2: Kac's Exact Diagonal Return-Time Identity & Cycle Graph `C_n` -/

private lemma kac_diagonal_identity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h : V × V → ℝ} (hh : IsMeetingTime G h) :
    ∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x =
      (1 / 2 : ℝ) * (∑ v : V, (G.degree v : ℝ)) ^ 2 := by
  have hdeg_ne : ∀ u : V, (G.degree u : ℝ) ≠ 0 := fun u => by
    exact_mod_cast (ne_of_gt (degree_pos_of_connected hconn hcard u))
  have htot_zero :
      ∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.degree v : ℝ) * walkGenerator G h (u, v) = 0 := by
    have hsplit : ∀ u v : V,
        (G.degree u : ℝ) * (G.degree v : ℝ) * walkGenerator G h (u, v) =
          (G.degree v : ℝ) * (∑ w ∈ G.neighborFinset u, (h (w, v) - h (u, v))) +
          (G.degree u : ℝ) * (∑ w ∈ G.neighborFinset v, (h (u, w) - h (u, v))) := by
      intro u v
      unfold walkGenerator
      have hdu := hdeg_ne u
      have hdv := hdeg_ne v
      field_simp
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hpart1 :
        ∑ u : V, ∑ v : V, (G.degree v : ℝ) * ∑ w ∈ G.neighborFinset u, (h (w, v) - h (u, v)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [← Finset.mul_sum]
      suffices hinner : ∑ u : V, ∑ w ∈ G.neighborFinset u, (h (w, v) - h (u, v)) = 0 by
        rw [hinner, mul_zero]
      simp_rw [Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have hite : ∀ f : V → V → ℝ,
          ∑ u : V, ∑ w ∈ G.neighborFinset u, f u w =
            ∑ u : V, ∑ w : V, if G.Adj u w then f u w else 0 := by
        intro f
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hite (fun _ w => h (w, v)), hite (fun u _ => h (u, v))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      simp [G.adj_comm]
    have hpart2 :
        ∑ u : V, ∑ v : V, (G.degree u : ℝ) * ∑ w ∈ G.neighborFinset v, (h (u, w) - h (u, v)) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [← Finset.mul_sum]
      suffices hinner : ∑ v : V, ∑ w ∈ G.neighborFinset v, (h (u, w) - h (u, v)) = 0 by
        rw [hinner, mul_zero]
      simp_rw [Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have hite : ∀ f : V → V → ℝ,
          ∑ v : V, ∑ w ∈ G.neighborFinset v, f v w =
            ∑ v : V, ∑ w : V, if G.Adj v w then f v w else 0 := by
        intro f
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hite (fun _ w => h (u, w)), hite (fun v _ => h (u, v))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      simp [G.adj_comm]
    rw [hpart1, hpart2, add_zero]
  have hdiag_val : ∀ x : V, walkGenerator G h (x, x) = 2 * returnTime G h x - 1 := by
    intro x
    unfold walkGenerator returnTime
    have hs : ∑ w ∈ G.neighborFinset x, (h (w, x) - h (x, x)) =
        ∑ w ∈ G.neighborFinset x, h (x, w) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hh.1 x, sub_zero, meetingTime_symm hconn hcard hh w x]
    have hs2 : ∑ w ∈ G.neighborFinset x, (h (x, w) - h (x, x)) =
        ∑ w ∈ G.neighborFinset x, h (x, w) := by
      refine Finset.sum_congr rfl fun w _ => by rw [hh.1 x, sub_zero]
    rw [hs, hs2]
    ring
  have hdecomp :
      ∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.degree v : ℝ) * walkGenerator G h (u, v) =
        ∑ u : V, ∑ v : V,
          ((if u = v then (G.degree u : ℝ) ^ 2 * (2 * returnTime G h u) else 0) -
            (G.degree u : ℝ) * (G.degree v : ℝ)) := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst huv
      rw [hdiag_val u, if_pos rfl]
      ring
    · rw [hh.2 u v huv, if_neg huv]
      ring
  rw [hdecomp] at htot_zero
  simp_rw [Finset.sum_sub_distrib] at htot_zero
  have h1 : (∑ u : V, ∑ v : V, if u = v then (G.degree u : ℝ) ^ 2 * (2 * returnTime G h u) else 0) =
      2 * ∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte]; ring
    · intro v _ hvu; simp [Ne.symm hvu]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have h2 : (∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.degree v : ℝ)) =
      (∑ v : V, (G.degree v : ℝ)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  rw [h1, h2] at htot_zero
  linarith

private lemma sum_degrees_ge_twice_pred {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    2 * (Fintype.card V - 1) ≤ ∑ v : V, G.degree v := by
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h1
  have h2 := G.sum_degrees_eq_twice_card_edges
  omega

private lemma stationary_avg_and_max_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h : V × V → ℝ} (hh : IsMeetingTime G h)
    {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) :
    ((Fintype.card V : ℝ) - 1) / (d : ℝ) ≤
      (∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x) /
        (∑ x : V, (G.degree x : ℝ) ^ 2) ∧
    ∃ x : V, ((Fintype.card V : ℝ) - 1) / (d : ℝ) ≤ returnTime G h x := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hd_pos : 0 < d := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact lt_of_lt_of_le (degree_pos_of_connected hconn hcard v₀) (hd v₀)
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hsum_deg_pos : 0 < ∑ v : V, (G.degree v : ℝ) := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine Finset.sum_pos (fun v _ => ?_) Finset.univ_nonempty
    exact_mod_cast degree_pos_of_connected hconn hcard v
  have hsum_sq_pos : 0 < ∑ x : V, (G.degree x : ℝ) ^ 2 := by
    refine Finset.sum_pos (fun v _ => ?_) Finset.univ_nonempty
    have hdv : (0 : ℝ) < (G.degree v : ℝ) := by
      exact_mod_cast degree_pos_of_connected hconn hcard v
    positivity
  have hsq_le : ∑ x : V, (G.degree x : ℝ) ^ 2 ≤ (d : ℝ) * ∑ v : V, (G.degree v : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hvd : (G.degree v : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd v
    have hv0 : (0 : ℝ) ≤ (G.degree v : ℝ) := by positivity
    nlinarith
  have hsum_ge : 2 * ((Fintype.card V : ℝ) - 1) ≤ ∑ v : V, (G.degree v : ℝ) := by
    have hnat := sum_degrees_ge_twice_pred hconn
    have hcast : ((2 * (Fintype.card V - 1) : ℕ) : ℝ) ≤ ((∑ v : V, G.degree v : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)] at hcast
    exact hcast
  have havg : ((Fintype.card V : ℝ) - 1) / (d : ℝ) ≤
      (∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x) /
        (∑ x : V, (G.degree x : ℝ) ^ 2) := by
    rw [kac_diagonal_identity hconn hcard hh, div_le_div_iff₀ hd_posR hsum_sq_pos]
    have h1 : ((Fintype.card V : ℝ) - 1) * (∑ x : V, (G.degree x : ℝ) ^ 2) ≤
        ((Fintype.card V : ℝ) - 1) * ((d : ℝ) * ∑ v : V, (G.degree v : ℝ)) :=
      mul_le_mul_of_nonneg_left hsq_le (by
        have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
        linarith)
    have h2 : ((Fintype.card V : ℝ) - 1) * ((d : ℝ) * ∑ v : V, (G.degree v : ℝ)) ≤
        (1 / 2 : ℝ) * (∑ v : V, (G.degree v : ℝ)) ^ 2 * (d : ℝ) := by
      nlinarith
    exact le_trans h1 h2
  refine ⟨havg, ?_⟩
  by_contra hno
  push Not at hno
  have hlt : ∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x <
      ∑ x : V, (G.degree x : ℝ) ^ 2 * (((Fintype.card V : ℝ) - 1) / (d : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => ?_
    have hdx : (0 : ℝ) < (G.degree x : ℝ) ^ 2 := by
      have : (0 : ℝ) < (G.degree x : ℝ) := by
        exact_mod_cast degree_pos_of_connected hconn hcard x
      positivity
    exact mul_lt_mul_of_pos_left (hno x) hdx
  rw [← Finset.sum_mul] at hlt
  have := (le_div_iff₀ hsum_sq_pos).mp havg
  linarith

private lemma cycleGraph_connected {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  suffices hreach0 : ∀ w : Fin n, (cycleGraph n).Reachable ⟨0, by omega⟩ w from
    (hreach0 u).symm.trans (hreach0 v)
  intro ⟨k, hk⟩
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    have ih' := ih (by omega)
    refine ih'.trans (SimpleGraph.Adj.reachable ?_)
    refine ⟨by intro h; simp [Fin.ext_iff] at h, Or.inl ?_⟩
    exact Nat.mod_eq_of_lt hk

private lemma cycleGraph_degree {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    (cycleGraph n).degree x = 2 := by
  let nxt : Fin n := ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let prv : Fin n := ⟨(x.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hne : nxt ≠ prv := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp only [nxt, prv] at hv
    by_cases hx0 : x.val = 0
    · rw [hx0] at hv
      have h1 : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (0 + n - 1) % n = n - 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hv
      omega
    · by_cases hxn : x.val + 1 = n
      · have h1 : (x.val + 1) % n = 0 := by rw [hxn, Nat.mod_self]
        have h2 : (x.val + n - 1) % n = x.val - 1 := by
          rw [show x.val + n - 1 = (x.val - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (x.val + 1) % n = x.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (x.val + n - 1) % n = x.val - 1 := by
          rw [show x.val + n - 1 = (x.val - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
  have hset : (cycleGraph n).neighborFinset x = {nxt, prv} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    simp only [cycleGraph, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxy, h1 | h2⟩
      · left; ext; exact h1.symm
      · right; ext
        dsimp only [prv]
        by_cases hy : y.val + 1 = n
        · rw [hy, Nat.mod_self] at h2
          rw [← h2, Nat.mod_eq_of_lt (by omega : 0 + n - 1 < n)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : y.val + 1 < n)] at h2
          rw [← h2, show y.val + 1 + n - 1 = y.val + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt y.isLt]
    · rintro (rfl | rfl)
      · refine ⟨?_, Or.inl rfl⟩
        intro h
        have hv := congr_arg Fin.val h
        dsimp only [nxt] at hv
        by_cases hxn : x.val + 1 = n
        · rw [hxn, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega : x.val + 1 < n)] at hv; omega
      · refine ⟨?_, Or.inr ?_⟩
        · intro h
          have hv := congr_arg Fin.val h
          dsimp only [prv] at hv
          by_cases hx0 : x.val = 0
          · rw [hx0, Nat.mod_eq_of_lt (by omega : 0 + n - 1 < n)] at hv; omega
          · rw [show x.val + n - 1 = (x.val - 1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : x.val - 1 < n)] at hv; omega
        · dsimp only [prv]
          by_cases hx0 : x.val = 0
          · rw [hx0, Nat.mod_eq_of_lt (by omega : 0 + n - 1 < n),
              show 0 + n - 1 + 1 = n by omega, Nat.mod_self]
          · rw [show x.val + n - 1 = (x.val - 1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : x.val - 1 < n),
              show x.val - 1 + 1 = x.val by omega, Nat.mod_eq_of_lt x.isLt]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_pair hne]

private lemma cycleGraph_returnTime {n : ℕ} (hn : 3 ≤ n)
    {h : Fin n × Fin n → ℝ} (hh : IsMeetingTime (cycleGraph n) h) (x : Fin n) :
    returnTime (cycleGraph n) h x = (n : ℝ) / 2 := by
  let rot : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        ext; dsimp only
        by_cases hi : i.val + 1 = n
        · rw [hi, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 0 + n - 1 < n)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n),
            show i.val + 1 + n - 1 = i.val + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i => by
        ext; dsimp only
        by_cases hi : i.val = 0
        · rw [hi, Nat.mod_eq_of_lt (by omega : 0 + n - 1 < n),
            show 0 + n - 1 + 1 = n by omega, Nat.mod_self]
        · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.val - 1 < n),
            show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt] }
  have hrot_adj : ∀ u v : Fin n, (cycleGraph n).Adj (rot u) (rot v) ↔ (cycleGraph n).Adj u v := by
    intro u v
    have hmod_iff : ∀ a b : Fin n,
        ((a.val + 1) % n + 1) % n = (b.val + 1) % n ↔ (a.val + 1) % n = b.val := by
      intro a b
      constructor
      · intro heq
        have hlt1 : (a.val + 1) % n < n := Nat.mod_lt _ (by omega)
        have hlt2 : b.val < n := b.isLt
        by_cases h1 : (a.val + 1) % n + 1 = n <;> by_cases h2' : b.val + 1 = n
        · omega
        · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega : b.val + 1 < n)] at heq; omega
        · rw [h2', Nat.mod_self, Nat.mod_eq_of_lt (by omega : (a.val + 1) % n + 1 < n)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega : (a.val + 1) % n + 1 < n),
            Nat.mod_eq_of_lt (by omega : b.val + 1 < n)] at heq; omega
      · intro heq; rw [heq]
    simp only [cycleGraph, rot.injective.ne_iff]
    exact and_congr_right fun _ => or_congr (hmod_iff u v) (hmod_iff v u)
  have hrot_nbr : ∀ u : Fin n,
      (cycleGraph n).neighborFinset (rot u) = ((cycleGraph n).neighborFinset u).map rot.toEmbedding := by
    intro u; ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hadj
      refine ⟨rot.symm w, ?_, rot.apply_symm_apply w⟩
      rw [← hrot_adj, rot.apply_symm_apply]
      exact hadj
    · rintro ⟨a, hadj, rfl⟩
      exact (hrot_adj u a).mpr hadj
  have hh_rot : IsMeetingTime (cycleGraph n) (fun q => h (rot q.1, rot q.2)) := by
    refine ⟨fun u => hh.1 (rot u), fun u v huv => ?_⟩
    have hL := hh.2 (rot u) (rot v) (rot.injective.ne huv)
    unfold walkGenerator at hL ⊢
    dsimp only at hL ⊢
    rw [cycleGraph_degree hn (rot u), cycleGraph_degree hn (rot v),
      hrot_nbr u, hrot_nbr v, Finset.sum_map, Finset.sum_map] at hL
    rw [cycleGraph_degree hn u, cycleGraph_degree hn v]
    exact hL
  have hconn := cycleGraph_connected hn
  have hcard : 2 ≤ Fintype.card (Fin n) := by simp; omega
  have hinv : ∀ u v : Fin n, h (rot u, rot v) = h (u, v) := fun u v =>
    congr_fun (meetingTime_unique hconn hcard hh_rot hh) (u, v)
  have hr_rot : ∀ u : Fin n, returnTime (cycleGraph n) h (rot u) = returnTime (cycleGraph n) h u := by
    intro u
    unfold returnTime
    rw [cycleGraph_degree hn (rot u), cycleGraph_degree hn u, hrot_nbr u, Finset.sum_map]
    congr 2
    refine Finset.sum_congr rfl fun w _ => hinv u w
  have hr_const : ∀ u : Fin n, returnTime (cycleGraph n) h u = returnTime (cycleGraph n) h ⟨0, by omega⟩ := by
    intro ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hrot_k : rot ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      rw [← hrot_k, hr_rot, ih (by omega)]
  have hkac := kac_diagonal_identity hconn hcard hh
  simp_rw [cycleGraph_degree hn, hr_const] at hkac
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hkac
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [hr_const x]
  nlinarith

/-! ### Section 3: Path Graph `P_n` Properties and Smooth Lyapunov Barrier `u(x, y)` -/

private lemma pathGraph_connected {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  suffices hreach0 : ∀ w : Fin n, (pathGraph n).Reachable ⟨0, by omega⟩ w from
    (hreach0 u).symm.trans (hreach0 v)
  intro ⟨k, hk⟩
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih => exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))

private lemma pathGraph_nbr_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  simp only [pathGraph, Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma pathGraph_nbr_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  simp only [pathGraph, Finset.mem_singleton, Fin.ext_iff]
  have := y.isLt
  omega

private lemma pathGraph_nbr_mid {n : ℕ} (i : Fin n) (hi0 : 0 < i.val) (hin : i.val + 1 < n) :
    (pathGraph n).neighborFinset i = {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  simp only [pathGraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  have := y.isLt
  omega

private lemma pathGraph_degree_le_two {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    (pathGraph n).degree x ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hxlt := x.isLt
  by_cases h0 : x.val = 0
  · have hx : x = ⟨0, by omega⟩ := Fin.ext h0
    rw [hx, pathGraph_nbr_zero hn]; simp
  · by_cases hl : x.val + 1 = n
    · have hx : x = ⟨n - 1, by omega⟩ := Fin.ext (show x.val = n - 1 by omega)
      rw [hx, pathGraph_nbr_last hn]; simp
    · rw [pathGraph_nbr_mid x (by omega) (by omega)]
      exact Finset.card_le_two

/-- Smooth barrier function `u_M(x, y)` on the upper wedge `0 ≤ x ≤ y`. -/
private noncomputable def barrierU (M x y : ℝ) : ℝ :=
  (1 / Real.pi) * (y ^ 2 - x ^ 2) * Real.log (M / (x ^ 2 + y ^ 2)) +
  (4 / Real.pi) * x * y * Real.arctan (x / y) -
  (1 / 2 : ℝ) * (x ^ 2 + y ^ 2)

private lemma barrierU_diag {M x : ℝ} (hx : 0 < x) : barrierU M x x = 0 := by
  unfold barrierU
  rw [div_self (ne_of_gt hx), Real.arctan_one]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp
  ring

private lemma barrierU_zero_zero (M : ℝ) : barrierU M 0 0 = 0 := by
  unfold barrierU
  simp

private lemma barrierU_even_x (M x y : ℝ) : barrierU M (-x) y = barrierU M x y := by
  unfold barrierU
  rw [neg_sq, neg_div, Real.arctan_neg]
  ring

private lemma barrierU_hasDerivAt_x {M x y : ℝ} (hM : 0 < M) (hy : 0 < y) :
    HasDerivAt (fun s => barrierU M s y)
      (-(2 / Real.pi) * x * Real.log (M / (x ^ 2 + y ^ 2)) +
        (4 / Real.pi) * y * Real.arctan (x / y) + (2 / Real.pi - 1) * x) x := by
  have hr2 : 0 < x ^ 2 + y ^ 2 := by positivity
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hr20 : x ^ 2 + y ^ 2 ≠ 0 := ne_of_gt hr2
  have h1 : HasDerivAt (fun s => (1 / Real.pi) * (y ^ 2 - s ^ 2))
      ((1 / Real.pi) * (-(2 * x))) x := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact (hp.const_sub (y ^ 2)).const_mul (1 / Real.pi)
  have hlog : HasDerivAt (fun s => Real.log (M / (s ^ 2 + y ^ 2)))
      (-(2 * x) / (x ^ 2 + y ^ 2)) x := by
    have hden : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    have hquot := (hasDerivAt_const x M).div hden hr20
    have hl := hquot.log (ne_of_gt (div_pos hM hr2))
    exact hl.congr_deriv (by dsimp only [Pi.div_apply]; field_simp; ring)
  have hterm1 := h1.mul hlog
  have hatan : HasDerivAt (fun s => Real.arctan (s / y)) (y / (x ^ 2 + y ^ 2)) x := by
    have hdiv : HasDerivAt (fun s : ℝ => s / y) (1 / y) x := (hasDerivAt_id x).div_const y
    have ha := (Real.hasDerivAt_arctan (x / y)).comp x hdiv
    have h1x : 1 + (x / y) ^ 2 ≠ 0 := by positivity
    exact ha.congr_deriv (by field_simp; ring)
  have h2 : HasDerivAt (fun s => (4 / Real.pi) * s * y) ((4 / Real.pi) * y) x := by
    have := ((hasDerivAt_id x).const_mul (4 / Real.pi)).mul_const y
    exact this.congr_deriv (by ring)
  have hterm2 := h2.mul hatan
  have hterm3 : HasDerivAt (fun s => (1 / 2 : ℝ) * (s ^ 2 + y ^ 2)) x x := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    exact (hp.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  exact ((hterm1.add hterm2).sub hterm3).congr_deriv (by field_simp; ring)

private lemma barrierU_hasDerivAt_xx {M x y : ℝ} (hM : 0 < M) (hy : 0 < y) :
    HasDerivAt (fun s => -(2 / Real.pi) * s * Real.log (M / (s ^ 2 + y ^ 2)) +
        (4 / Real.pi) * y * Real.arctan (s / y) + (2 / Real.pi - 1) * s)
      (-(2 / Real.pi) * Real.log (M / (x ^ 2 + y ^ 2)) + 6 / Real.pi - 1) x := by
  have hr2 : 0 < x ^ 2 + y ^ 2 := by positivity
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hr20 : x ^ 2 + y ^ 2 ≠ 0 := ne_of_gt hr2
  have hlog : HasDerivAt (fun s => Real.log (M / (s ^ 2 + y ^ 2)))
      (-(2 * x) / (x ^ 2 + y ^ 2)) x := by
    have hden : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    have hquot := (hasDerivAt_const x M).div hden hr20
    exact (hquot.log (ne_of_gt (div_pos hM hr2))).congr_deriv (by dsimp only [Pi.div_apply]; field_simp; ring)
  have h1 : HasDerivAt (fun s => -(2 / Real.pi) * s) (-(2 / Real.pi)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(2 / Real.pi))
  have hterm1 := h1.mul hlog
  have hatan : HasDerivAt (fun s => Real.arctan (s / y)) (y / (x ^ 2 + y ^ 2)) x := by
    have hdiv : HasDerivAt (fun s : ℝ => s / y) (1 / y) x := (hasDerivAt_id x).div_const y
    have ha := (Real.hasDerivAt_arctan (x / y)).comp x hdiv
    have h1x : 1 + (x / y) ^ 2 ≠ 0 := by positivity
    exact ha.congr_deriv (by field_simp; ring)
  have hterm2 := hatan.const_mul ((4 / Real.pi) * y)
  have hterm3 : HasDerivAt (fun s => (2 / Real.pi - 1) * s) (2 / Real.pi - 1) x := by
    simpa using (hasDerivAt_id x).const_mul (2 / Real.pi - 1)
  exact ((hterm1.add hterm2).add hterm3).congr_deriv (by field_simp; ring)

private lemma barrierU_hasDerivAt_y {M x y : ℝ} (hM : 0 < M) (hy : 0 < y) :
    HasDerivAt (fun t => barrierU M x t)
      ((2 / Real.pi) * y * Real.log (M / (x ^ 2 + y ^ 2)) +
        (4 / Real.pi) * x * Real.arctan (x / y) - (2 / Real.pi + 1) * y) y := by
  have hr2 : 0 < x ^ 2 + y ^ 2 := by positivity
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hr20 : x ^ 2 + y ^ 2 ≠ 0 := ne_of_gt hr2
  have h1 : HasDerivAt (fun t => (1 / Real.pi) * (t ^ 2 - x ^ 2))
      ((1 / Real.pi) * (2 * y)) y := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2 - x ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).sub_const (x ^ 2)
    exact hp.const_mul (1 / Real.pi)
  have hlog : HasDerivAt (fun t => Real.log (M / (x ^ 2 + t ^ 2)))
      (-(2 * y) / (x ^ 2 + y ^ 2)) y := by
    have hden : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
    have hquot := (hasDerivAt_const y M).div hden hr20
    exact (hquot.log (ne_of_gt (div_pos hM hr2))).congr_deriv (by dsimp only [Pi.div_apply]; field_simp; ring)
  have hterm1 := h1.mul hlog
  have hatan : HasDerivAt (fun t => Real.arctan (x / t)) (-x / (x ^ 2 + y ^ 2)) y := by
    have hdiv : HasDerivAt (fun t : ℝ => x / t) (-x / y ^ 2) y := by
      have := (hasDerivAt_const y x).div (hasDerivAt_id y) hy0
      exact this.congr_deriv (by dsimp only [id_eq]; ring)
    have h1x : 1 + (x / y) ^ 2 ≠ 0 := by positivity
    exact ((Real.hasDerivAt_arctan (x / y)).comp y hdiv).congr_deriv (by field_simp; ring)
  have h2 : HasDerivAt (fun t => (4 / Real.pi) * x * t) ((4 / Real.pi) * x) y := by
    simpa using (hasDerivAt_id y).const_mul ((4 / Real.pi) * x)
  have hterm2 := h2.mul hatan
  have hterm3 : HasDerivAt (fun t => (1 / 2 : ℝ) * (x ^ 2 + t ^ 2)) y y := by
    have hp : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
    exact (hp.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  exact ((hterm1.add hterm2).sub hterm3).congr_deriv (by field_simp; ring)

private lemma barrierU_hasDerivAt_yy {M x y : ℝ} (hM : 0 < M) (hy : 0 < y) :
    HasDerivAt (fun t => (2 / Real.pi) * t * Real.log (M / (x ^ 2 + t ^ 2)) +
        (4 / Real.pi) * x * Real.arctan (x / t) - (2 / Real.pi + 1) * t)
      ((2 / Real.pi) * Real.log (M / (x ^ 2 + y ^ 2)) - 6 / Real.pi - 1) y := by
  have hr2 : 0 < x ^ 2 + y ^ 2 := by positivity
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hr20 : x ^ 2 + y ^ 2 ≠ 0 := ne_of_gt hr2
  have hlog : HasDerivAt (fun t => Real.log (M / (x ^ 2 + t ^ 2)))
      (-(2 * y) / (x ^ 2 + y ^ 2)) y := by
    have hden : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
    have hquot := (hasDerivAt_const y M).div hden hr20
    exact (hquot.log (ne_of_gt (div_pos hM hr2))).congr_deriv (by dsimp only [Pi.div_apply]; field_simp; ring)
  have h1 : HasDerivAt (fun t => (2 / Real.pi) * t) (2 / Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul (2 / Real.pi)
  have hterm1 := h1.mul hlog
  have hatan : HasDerivAt (fun t => Real.arctan (x / t)) (-x / (x ^ 2 + y ^ 2)) y := by
    have hdiv : HasDerivAt (fun t : ℝ => x / t) (-x / y ^ 2) y := by
      have := (hasDerivAt_const y x).div (hasDerivAt_id y) hy0
      exact this.congr_deriv (by dsimp only [id_eq]; ring)
    have h1x : 1 + (x / y) ^ 2 ≠ 0 := by positivity
    exact ((Real.hasDerivAt_arctan (x / y)).comp y hdiv).congr_deriv (by field_simp; ring)
  have hterm2 := hatan.const_mul ((4 / Real.pi) * x)
  have hterm3 : HasDerivAt (fun t => (2 / Real.pi + 1) * t) (2 / Real.pi + 1) y := by
    simpa using (hasDerivAt_id y).const_mul (2 / Real.pi + 1)
  exact ((hterm1.add hterm2).sub hterm3).congr_deriv (by field_simp; ring)

/-- 1D second-difference integral identity via explicit antiderivative. -/
private lemma second_diff_eq_integral {f f' f'' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x ∈ Set.Icc (a - 1) (a + 1), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (a - 1) (a + 1), HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Set.Icc (a - 1) (a + 1))) :
    f (a + 1) + f (a - 1) - 2 * f a =
      ∫ t in (0 : ℝ)..1, (1 - t) * (f'' (a + t) + f'' (a - t)) := by
  let F : ℝ → ℝ := fun t => (1 - t) * (f' (a + t) - f' (a - t)) + (f (a + t) + f (a - t))
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - t) * (f'' (a + t) + f'' (a - t))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hmem1 : a + t ∈ Set.Icc (a - 1) (a + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmem2 : a - t ∈ Set.Icc (a - 1) (a + 1) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hadd : HasDerivAt (fun s => a + s) 1 t := (hasDerivAt_id t).const_add a
    have hsub : HasDerivAt (fun s => a - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub a
    have h1 : HasDerivAt (fun s => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hfp1 := (hf' (a + t) hmem1).comp t hadd
    have hfp2 := (hf' (a - t) hmem2).comp t hsub
    have hf1 := (hf (a + t) hmem1).comp t hadd
    have hf2 := (hf (a - t) hmem2).comp t hsub
    exact ((h1.mul (hfp1.sub hfp2)).add (hf1.add hf2)).congr_deriv (by
      dsimp only [Function.comp_apply, Pi.sub_apply]
      ring)
  have hcont : ContinuousOn (fun t => (1 - t) * (f'' (a + t) + f'' (a - t))) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine (continuous_const.sub continuous_id).continuousOn.mul (ContinuousOn.add ?_ ?_)
    · exact hf''.comp (continuous_const.add continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · exact hf''.comp (continuous_const.sub continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable
  dsimp only [F] at hint
  simp only [add_zero, sub_zero, sub_self, zero_mul, zero_add, one_mul] at hint
  linarith

private lemma three_lt_log_fifty : (3 : ℝ) < Real.log 50 := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3 : Real.exp 3 < 50 := by
    calc Real.exp 3 = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
      _ = (Real.exp 1) ^ 3 := Real.exp_nat_mul 1 3
      _ < 3 ^ 3 := by gcongr
      _ < 50 := by norm_num
  rw [← Real.log_exp 3]
  exact Real.log_lt_log (Real.exp_pos 3) he3

private lemma log_five_lt_two : Real.log 5 < 2 := by
  have he : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (5 : ℝ) < Real.exp 2 := by
    calc (5 : ℝ) < (2.5 : ℝ) ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := by gcongr
      _ = Real.exp ((2 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 2).symm
      _ = Real.exp 2 := by norm_num
  rw [← Real.log_exp 2]
  exact Real.log_lt_log (by norm_num) he2

private lemma barrierU_mono_y {n : ℕ} (hn : 2 ≤ n) {x y₁ y₂ : ℝ}
    (hx0 : 0 ≤ x) (hy1_pos : 0 < y₁) (hy12 : y₁ ≤ y₂) (hy2_le : y₂ ≤ (n : ℝ)) (hx_le : x ≤ y₂) :
    barrierU (100 * (n : ℝ) ^ 2) x y₁ ≤ barrierU (100 * (n : ℝ) ^ 2) x y₂ := by
  set M := 100 * (n : ℝ) ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM_pos : 0 < M := by positivity
  have hmono : MonotoneOn (fun t => barrierU M x t) (Set.Icc y₁ y₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc y₁ y₂) ?_ ?_ ?_
    · exact fun t ht => (barrierU_hasDerivAt_y hM_pos (lt_of_lt_of_le hy1_pos ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact (barrierU_hasDerivAt_y hM_pos (lt_of_lt_of_le hy1_pos ht'.1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have ht_pos : 0 < t := lt_of_lt_of_le hy1_pos ht'.1
      rw [(barrierU_hasDerivAt_y hM_pos ht_pos).deriv]
      have hden_le : x ^ 2 + t ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by
        have hx_n : x ≤ (n : ℝ) := le_trans hx_le hy2_le
        have ht_n : t ≤ (n : ℝ) := le_trans ht'.2 hy2_le
        nlinarith
      have hratio : (50 : ℝ) ≤ M / (x ^ 2 + t ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        dsimp only [M]; nlinarith
      have hlog : (3 : ℝ) ≤ Real.log (M / (x ^ 2 + t ^ 2)) :=
        le_trans (le_of_lt three_lt_log_fifty) (Real.log_le_log (by norm_num) hratio)
      have hatan_nn : 0 ≤ (4 / Real.pi) * x * Real.arctan (x / t) := by
        have h1 : 0 ≤ x / t := div_nonneg hx0 (le_of_lt ht_pos)
        have h2 : 0 ≤ Real.arctan (x / t) := by
          rw [← Real.arctan_zero]; exact Real.arctan_mono h1
        exact mul_nonneg (mul_nonneg (by positivity) hx0) h2
      have hcoeff : 0 ≤ (2 / Real.pi) * Real.log (M / (x ^ 2 + t ^ 2)) - (2 / Real.pi + 1) := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hpi0 : 0 < Real.pi := Real.pi_pos
        have h4 : (4 : ℝ) / Real.pi > 1 := (one_lt_div hpi0).mpr hpi4
        have h6 : (2 / Real.pi) * 3 - (2 / Real.pi + 1) = 4 / Real.pi - 1 := by ring
        have hmul : (2 / Real.pi) * 3 ≤ (2 / Real.pi) * Real.log (M / (x ^ 2 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        linarith
      nlinarith
  exact hmono ⟨le_rfl, hy12⟩ ⟨hy12, le_rfl⟩ hy12

private lemma barrierU_nonneg {n : ℕ} (hn : 2 ≤ n) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x < y) (hy_le : y ≤ (n : ℝ)) :
    0 ≤ barrierU (100 * (n : ℝ) ^ 2) x y := by
  set M := 100 * (n : ℝ) ^ 2
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · unfold barrierU
    simp only [sq, mul_zero, zero_mul, sub_zero, zero_add, zero_div, Real.arctan_zero]
    have hratio : (50 : ℝ) ≤ M / (y * y) := by
      rw [le_div_iff₀ (by positivity)]
      dsimp only [M]; nlinarith
    have hlog : (3 : ℝ) ≤ Real.log (M / (y * y)) :=
      le_trans (le_of_lt three_lt_log_fifty) (Real.log_le_log (by norm_num) hratio)
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have h34 : (1 / 2 : ℝ) ≤ (1 / Real.pi) * Real.log (M / (y * y)) := by
      have : (1 / Real.pi) * 3 ≤ (1 / Real.pi) * Real.log (M / (y * y)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have h1 : (1 / 2 : ℝ) ≤ (1 / Real.pi) * 3 := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) hpi0]; linarith
      linarith
    nlinarith [mul_nonneg (le_of_lt hxy) (le_of_lt hxy)]
  · rw [← barrierU_diag (M := M) hx_pos]
    exact barrierU_mono_y hn hx0 hx_pos (le_of_lt hxy) hy_le (le_of_lt hxy)

/-- Core 2nd-difference bound: for `y ≥ 2`, `0 ≤ x < y`, `(Δ_x u + Δ_y u)/2 ≤ -1/2`. -/
private lemma barrierU_laplacian_le {M x y : ℝ} (hM : 0 < M)
    (hx0 : 0 ≤ x) (hxy : x < y) (hy2 : 2 ≤ y) :
    (1 / 2 : ℝ) * ((barrierU M (x + 1) y + barrierU M (x - 1) y - 2 * barrierU M x y) +
      (barrierU M x (y + 1) + barrierU M x (y - 1) - 2 * barrierU M x y)) ≤ -1 / 2 := by
  have hy_pos : 0 < y := by linarith
  have hdx := second_diff_eq_integral (a := x)
    (f := fun s => barrierU M s y)
    (f' := fun s => -(2 / Real.pi) * s * Real.log (M / (s ^ 2 + y ^ 2)) +
      (4 / Real.pi) * y * Real.arctan (s / y) + (2 / Real.pi - 1) * s)
    (f'' := fun s => -(2 / Real.pi) * Real.log (M / (s ^ 2 + y ^ 2)) + 6 / Real.pi - 1)
    (fun s _ => barrierU_hasDerivAt_x hM hy_pos)
    (fun s _ => barrierU_hasDerivAt_xx hM hy_pos)
    (by
      refine ((ContinuousOn.mul continuousOn_const ?_).add continuousOn_const).sub continuousOn_const
      refine ContinuousOn.log ?_ (fun s _ => ne_of_gt (div_pos hM (by positivity)))
      exact continuousOn_const.div ((continuous_pow 2).add continuous_const).continuousOn
        (fun s _ => ne_of_gt (by positivity)))
  have hdy := second_diff_eq_integral (a := y)
    (f := fun t => barrierU M x t)
    (f' := fun t => (2 / Real.pi) * t * Real.log (M / (x ^ 2 + t ^ 2)) +
      (4 / Real.pi) * x * Real.arctan (x / t) - (2 / Real.pi + 1) * t)
    (f'' := fun t => (2 / Real.pi) * Real.log (M / (x ^ 2 + t ^ 2)) - 6 / Real.pi - 1)
    (fun t ht => barrierU_hasDerivAt_y hM (by linarith [ht.1]))
    (fun t ht => barrierU_hasDerivAt_yy hM (by linarith [ht.1]))
    (by
      refine ((ContinuousOn.mul continuousOn_const ?_).sub continuousOn_const).sub continuousOn_const
      refine ContinuousOn.log ?_ (fun t ht => ne_of_gt (div_pos hM (by
        have : 0 < t := by linarith [ht.1]
        positivity)))
      exact continuousOn_const.div (continuous_const.add (continuous_pow 2)).continuousOn
        (fun t ht => ne_of_gt (by
          have : 0 < t := by linarith [ht.1]
          positivity)))
  have hcont_x : ContinuousOn (fun t : ℝ => (1 - t) *
      ((-(2 / Real.pi) * Real.log (M / ((x + t) ^ 2 + y ^ 2)) + 6 / Real.pi - 1) +
       (-(2 / Real.pi) * Real.log (M / ((x - t) ^ 2 + y ^ 2)) + 6 / Real.pi - 1)))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine (continuous_const.sub continuous_id).continuousOn.mul (ContinuousOn.add ?_ ?_)
    · refine ((continuousOn_const.mul (ContinuousOn.log ?_ (fun t _ => ne_of_gt (div_pos hM (by positivity))))).add
        continuousOn_const).sub continuousOn_const
      exact continuousOn_const.div (((continuous_const.add continuous_id).pow 2).add continuous_const).continuousOn
        (fun t _ => ne_of_gt (by positivity))
    · refine ((continuousOn_const.mul (ContinuousOn.log ?_ (fun t _ => ne_of_gt (div_pos hM (by positivity))))).add
        continuousOn_const).sub continuousOn_const
      exact continuousOn_const.div (((continuous_const.sub continuous_id).pow 2).add continuous_const).continuousOn
        (fun t _ => ne_of_gt (by positivity))
  have hcont_y : ContinuousOn (fun t : ℝ => (1 - t) *
      (((2 / Real.pi) * Real.log (M / (x ^ 2 + (y + t) ^ 2)) - 6 / Real.pi - 1) +
       ((2 / Real.pi) * Real.log (M / (x ^ 2 + (y - t) ^ 2)) - 6 / Real.pi - 1)))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine (continuous_const.sub continuous_id).continuousOn.mul (ContinuousOn.add ?_ ?_)
    · refine ((continuousOn_const.mul (ContinuousOn.log ?_ (fun t ht => by
        have hyt : 0 < y + t := by linarith [ht.1]
        exact ne_of_gt (div_pos hM (by positivity))))).sub continuousOn_const).sub continuousOn_const
      exact continuousOn_const.div (continuous_const.add ((continuous_const.add continuous_id).pow 2)).continuousOn
        (fun t ht => by
          have hyt : 0 < y + t := by linarith [ht.1]
          exact ne_of_gt (by positivity))
    · refine ((continuousOn_const.mul (ContinuousOn.log ?_ (fun t ht => by
        have hyt : 0 < y - t := by linarith [ht.2]
        exact ne_of_gt (div_pos hM (by positivity))))).sub continuousOn_const).sub continuousOn_const
      exact continuousOn_const.div (continuous_const.add ((continuous_const.sub continuous_id).pow 2)).continuousOn
        (fun t ht => by
          have hyt : 0 < y - t := by linarith [ht.2]
          exact ne_of_gt (by positivity))
  rw [hdx, hdy, ← intervalIntegral.integral_add hcont_x.intervalIntegrable hcont_y.intervalIntegrable]
  have hpt_le : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (1 - t) * ((-(2 / Real.pi) * Real.log (M / ((x + t) ^ 2 + y ^ 2)) + 6 / Real.pi - 1) +
        (-(2 / Real.pi) * Real.log (M / ((x - t) ^ 2 + y ^ 2)) + 6 / Real.pi - 1)) +
      (1 - t) * (((2 / Real.pi) * Real.log (M / (x ^ 2 + (y + t) ^ 2)) - 6 / Real.pi - 1) +
        ((2 / Real.pi) * Real.log (M / (x ^ 2 + (y - t) ^ 2)) - 6 / Real.pi - 1)) ≤
      (1 - t) * (4 / Real.pi - 4) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 : 0 < (x + t) ^ 2 + y ^ 2 := by positivity
    have h2 : 0 < (x - t) ^ 2 + y ^ 2 := by positivity
    have h3 : 0 < x ^ 2 + (y + t) ^ 2 := by
      have hyt : 0 < y + t := by linarith [ht.1]
      positivity
    have h4 : 0 < x ^ 2 + (y - t) ^ 2 := by
      have hyt : 0 < y - t := by linarith [ht.2]
      positivity
    have hlog_eq :
        -Real.log (M / ((x + t) ^ 2 + y ^ 2)) - Real.log (M / ((x - t) ^ 2 + y ^ 2)) +
          Real.log (M / (x ^ 2 + (y + t) ^ 2)) + Real.log (M / (x ^ 2 + (y - t) ^ 2)) =
          Real.log ((((x + t) ^ 2 + y ^ 2) * ((x - t) ^ 2 + y ^ 2)) /
            ((x ^ 2 + (y + t) ^ 2) * (x ^ 2 + (y - t) ^ 2))) := by
      rw [Real.log_div (ne_of_gt hM) (ne_of_gt h1), Real.log_div (ne_of_gt hM) (ne_of_gt h2),
        Real.log_div (ne_of_gt hM) (ne_of_gt h3), Real.log_div (ne_of_gt hM) (ne_of_gt h4),
        Real.log_div (ne_of_gt (mul_pos h1 h2)) (ne_of_gt (mul_pos h3 h4)),
        Real.log_mul (ne_of_gt h1) (ne_of_gt h2), Real.log_mul (ne_of_gt h3) (ne_of_gt h4)]
      ring
    have hnum_den :
        ((x + t) ^ 2 + y ^ 2) * ((x - t) ^ 2 + y ^ 2) =
          (x ^ 2 + (y + t) ^ 2) * (x ^ 2 + (y - t) ^ 2) + 4 * (y ^ 2 - x ^ 2) * t ^ 2 := by ring
    have hratio_le :
        (((x + t) ^ 2 + y ^ 2) * ((x - t) ^ 2 + y ^ 2)) /
          ((x ^ 2 + (y + t) ^ 2) * (x ^ 2 + (y - t) ^ 2)) ≤ 5 := by
      rw [div_le_iff₀ (mul_pos h3 h4), hnum_den]
      have hden_ge : y ^ 2 * 1 ≤ (x ^ 2 + (y + t) ^ 2) * (x ^ 2 + (y - t) ^ 2) := by
        have ha : y ^ 2 ≤ x ^ 2 + (y + t) ^ 2 := by nlinarith [ht.1]
        have hb : 1 ≤ x ^ 2 + (y - t) ^ 2 := by nlinarith [ht.2]
        nlinarith [sq_nonneg x, sq_nonneg y]
      have hdiff_le : 4 * (y ^ 2 - x ^ 2) * t ^ 2 ≤ 4 * y ^ 2 := by
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        have hyx : y ^ 2 - x ^ 2 ≤ y ^ 2 := by nlinarith [sq_nonneg x]
        have hyx0 : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith
        nlinarith
      linarith
    have hlog_lt2 :
        Real.log ((((x + t) ^ 2 + y ^ 2) * ((x - t) ^ 2 + y ^ 2)) /
          ((x ^ 2 + (y + t) ^ 2) * (x ^ 2 + (y - t) ^ 2))) ≤ 2 :=
      le_trans (Real.log_le_log (div_pos (mul_pos h1 h2) (mul_pos h3 h4)) hratio_le)
        (le_of_lt log_five_lt_two)
    have hrearr :
        (1 - t) * ((-(2 / Real.pi) * Real.log (M / ((x + t) ^ 2 + y ^ 2)) + 6 / Real.pi - 1) +
          (-(2 / Real.pi) * Real.log (M / ((x - t) ^ 2 + y ^ 2)) + 6 / Real.pi - 1)) +
        (1 - t) * (((2 / Real.pi) * Real.log (M / (x ^ 2 + (y + t) ^ 2)) - 6 / Real.pi - 1) +
          ((2 / Real.pi) * Real.log (M / (x ^ 2 + (y - t) ^ 2)) - 6 / Real.pi - 1)) =
        (1 - t) * ((2 / Real.pi) *
          (-Real.log (M / ((x + t) ^ 2 + y ^ 2)) - Real.log (M / ((x - t) ^ 2 + y ^ 2)) +
            Real.log (M / (x ^ 2 + (y + t) ^ 2)) + Real.log (M / (x ^ 2 + (y - t) ^ 2))) - 4) := by
      ring
    rw [hrearr, hlog_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])
    have hmul := mul_le_mul_of_nonneg_left hlog_lt2 (show (0 : ℝ) ≤ 2 / Real.pi by positivity)
    have h22 : (2 / Real.pi) * 2 = 4 / Real.pi := by ring
    linarith
  have hint_le :
      ∫ t in (0 : ℝ)..1,
        ((1 - t) * ((-(2 / Real.pi) * Real.log (M / ((x + t) ^ 2 + y ^ 2)) + 6 / Real.pi - 1) +
          (-(2 / Real.pi) * Real.log (M / ((x - t) ^ 2 + y ^ 2)) + 6 / Real.pi - 1)) +
         (1 - t) * (((2 / Real.pi) * Real.log (M / (x ^ 2 + (y + t) ^ 2)) - 6 / Real.pi - 1) +
          ((2 / Real.pi) * Real.log (M / (x ^ 2 + (y - t) ^ 2)) - 6 / Real.pi - 1))) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * (4 / Real.pi - 4) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_x.add hcont_y).intervalIntegrable
      ((continuous_const.sub continuous_id).mul continuous_const).continuousOn.intervalIntegrable
      fun t ht => hpt_le t (by rwa [Set.uIcc_of_le zero_le_one])
  have hint_rhs : ∫ t in (0 : ℝ)..1, (1 - t) * (4 / Real.pi - 4) = 2 / Real.pi - 2 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t)
        intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_id]
    norm_num
    ring
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hinv_pi : 1 / Real.pi < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hhalf_rhs : (1 / 2 : ℝ) * (2 / Real.pi - 2) = 1 / Real.pi - 1 := by ring
  linarith

/-- Discrete Lyapunov upper bound on `P_n`: `r_{P_n}(0) ≤ 1/2 + (8/π) log n + 10`. -/
private lemma pathGraph_returnTime_upper {n : ℕ} (hn : 2 ≤ n)
    {h : Fin n × Fin n → ℝ} (hh : IsMeetingTime (pathGraph n) h) :
    returnTime (pathGraph n) h ⟨0, by omega⟩ ≤ 1 / 2 + (8 / Real.pi) * Real.log (n : ℝ) + 10 := by
  set M := 100 * (n : ℝ) ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM_pos : 0 < M := by positivity
  let W : Fin n × Fin n → ℝ := fun p =>
    if p.1 = p.2 then 0 else barrierU M (min p.1.val p.2.val : ℕ) (max p.1.val p.2.val : ℕ)
  have hW_symm : ∀ i j : Fin n, W (i, j) = W (j, i) := by
    intro i j
    dsimp only [W]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij, min_comm, max_comm]
  have hW_lt : ∀ i j : Fin n, i.val < j.val → W (i, j) = barrierU M (i.val : ℝ) (j.val : ℝ) := by
    intro i j hij
    have hne : i ≠ j := fun h => by omega
    dsimp only [W]
    rw [if_neg hne, Nat.min_eq_left (le_of_lt hij), Nat.max_eq_right (le_of_lt hij)]
  have hW_le : ∀ i j : Fin n, i.val ≤ j.val → W (i, j) = barrierU M (i.val : ℝ) (j.val : ℝ) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · have hij' : i = j := Fin.ext heq
      subst hij'
      simp only [W, ↓reduceIte]
      rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
      · rw [hi0, Nat.cast_zero, barrierU_zero_zero]
      · exact (barrierU_diag (by exact_mod_cast hi_pos)).symm
    · exact hW_lt i j hlt
  have hW_gen : ∀ i j : Fin n, i ≠ j → walkGenerator (pathGraph n) W (i, j) ≤ -1 / 2 := by
    suffices hlt_case : ∀ i j : Fin n, i.val < j.val →
        walkGenerator (pathGraph n) W (i, j) ≤ -1 / 2 by
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h2
      · exact hlt_case i j h1
      · have hsw : walkGenerator (pathGraph n) W (i, j) = walkGenerator (pathGraph n) W (j, i) := by
          have : W = fun q => W (q.2, q.1) := by ext ⟨a, b⟩; exact hW_symm a b
          conv_lhs => rw [this]
          exact walkGenerator_swap (pathGraph n) W i j
        rw [hsw]
        exact hlt_case j i h2
    intro i j hij
    by_cases hcorner : i.val = 0 ∧ j.val = 1
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hcorner.1
      have hj1 : j = ⟨1, by omega⟩ := Fin.ext hcorner.2
      rw [hi0, hj1]
      by_cases hn2 : n = 2
      · subst hn2
        unfold walkGenerator
        have hlast2 : (pathGraph 2).neighborFinset ⟨1, by omega⟩ = {⟨0, by omega⟩} :=
          pathGraph_nbr_last (n := 2) le_rfl
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
          pathGraph_nbr_zero le_rfl, hlast2]
        simp only [Finset.card_singleton, Nat.cast_one, div_one, one_mul, Finset.sum_singleton]
        have hW00 : W (⟨0, by omega⟩, ⟨0, by omega⟩) = 0 := by simp [W]
        have hW11 : W (⟨1, by omega⟩, ⟨1, by omega⟩) = 0 := by simp [W]
        rw [hW00, hW11, hW_lt ⟨0, by omega⟩ ⟨1, by omega⟩ (show (0 : ℕ) < 1 by norm_num)]
        simp only [Nat.cast_zero, Nat.cast_one]
        unfold barrierU
        simp only [sq, mul_zero, sub_zero, zero_add, mul_one, Real.arctan_zero, div_one]
        have hM400 : (50 : ℝ) ≤ M := by dsimp only [M]; norm_num
        have hlog : (3 : ℝ) ≤ Real.log M :=
          le_trans (le_of_lt three_lt_log_fifty) (Real.log_le_log (by norm_num) hM400)
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hpi0 : 0 < Real.pi := Real.pi_pos
        have h34 : (3 / 4 : ℝ) ≤ (1 / Real.pi) * Real.log M := by
          have h1 : (1 / Real.pi) * 3 ≤ (1 / Real.pi) * Real.log M :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          have h2 : (3 / 4 : ℝ) ≤ (1 / Real.pi) * 3 := by
            rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) hpi0]; linarith
          linarith
        linarith
      · have hn3 : 3 ≤ n := by omega
        unfold walkGenerator
        have hmid1 : (pathGraph n).neighborFinset ⟨1, by omega⟩ =
            {⟨0, by omega⟩, ⟨2, by omega⟩} := by
          rw [pathGraph_nbr_mid ⟨1, by omega⟩ (by norm_num) (by omega)]
          rfl
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
          pathGraph_nbr_zero hn, hmid1]
        have hne02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
        rw [Finset.card_singleton, Finset.card_pair hne02, Finset.sum_singleton,
          Finset.sum_pair hne02]
        have hW00 : W (⟨0, by omega⟩, ⟨0, by omega⟩) = 0 := by simp [W]
        have hW11 : W (⟨1, by omega⟩, ⟨1, by omega⟩) = 0 := by simp [W]
        rw [hW00, hW11, hW_lt ⟨0, by omega⟩ ⟨1, by omega⟩ (show (0 : ℕ) < 1 by norm_num),
          hW_lt ⟨0, by omega⟩ ⟨2, by omega⟩ (show (0 : ℕ) < 2 by norm_num)]
        simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, div_one, one_mul]
        unfold barrierU
        simp only [sq, mul_zero, zero_mul, sub_zero, zero_add, mul_one, zero_div, Real.arctan_zero,
          div_one]
        have hlog_div : Real.log (M / (2 * 2)) = Real.log M - 2 * Real.log 2 := by
          rw [Real.log_div (ne_of_gt hM_pos) (by norm_num),
            show Real.log (2 * 2 : ℝ) = 2 * Real.log 2 by
              rw [Real.log_mul (by norm_num) (by norm_num)]; ring]
        rw [hlog_div]
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hpi0 : 0 < Real.pi := Real.pi_pos
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
          have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have h2 : Real.exp (1 : ℝ) < 2 ^ 2 := by linarith
          have hlog4 := Real.log_lt_log (Real.exp_pos 1) h2
          rw [Real.log_exp, Real.log_pow] at hlog4
          norm_num at hlog4
          linarith
        have hbound : (1 / 2 : ℝ) ≤ (4 / Real.pi) * Real.log 2 := by
          have h1 : (4 / Real.pi) * (1 / 2) ≤ (4 / Real.pi) * Real.log 2 :=
            mul_le_mul_of_nonneg_left (le_of_lt hlog2) (by positivity)
          have h2 : (1 / 2 : ℝ) ≤ (4 / Real.pi) * (1 / 2) := by
            have : (1 : ℝ) ≤ 4 / Real.pi := (one_le_div hpi0).mpr (le_of_lt hpi4)
            linarith
          linarith
        have hval :
            0 - (1 / Real.pi * Real.log M + 0 - 1 / 2) +
              1 / 2 *
                (0 - (1 / Real.pi * Real.log M + 0 - 1 / 2) +
                  (1 / Real.pi * (2 * 2) * (Real.log M - 2 * Real.log 2) + 0 - 1 / 2 * (2 * 2) -
                    (1 / Real.pi * Real.log M + 0 - 1 / 2))) =
            -((4 / Real.pi) * Real.log 2) := by ring
        rw [hval]
        linarith
    · -- General case: `0 ≤ i < j ≤ n - 1` and `(i, j) ≠ (0, 1)`, so `j ≥ 2` and `n ≥ 3`
      have hj2 : 2 ≤ j.val := by omega
      have hn3 : 3 ≤ n := by omega
      set x : ℝ := (i.val : ℝ)
      set y : ℝ := (j.val : ℝ)
      have hterm_x :
          (1 / ((pathGraph n).degree i : ℝ)) *
            (∑ w ∈ (pathGraph n).neighborFinset i, (W (w, j) - W (i, j))) =
          (1 / 2 : ℝ) * (barrierU M (x + 1) y + barrierU M (x - 1) y - 2 * barrierU M x y) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi_eq, pathGraph_nbr_zero hn, Finset.card_singleton, Finset.sum_singleton]
          rw [hW_le ⟨1, by omega⟩ j (show (1 : ℕ) ≤ j.val by omega),
            hW_lt ⟨0, by omega⟩ j (show (0 : ℕ) < j.val by omega)]
          have hx0 : x = 0 := by dsimp only [x]; exact_mod_cast hi0
          rw [hx0, zero_add, zero_sub, barrierU_even_x]
          simp only [Nat.cast_one, Nat.cast_zero, div_one, one_mul]
          ring
        · have hi_mid : i.val + 1 < n := by omega
          rw [pathGraph_nbr_mid i (by omega) hi_mid]
          have hne_i : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
            intro h; have := congr_arg Fin.val h; dsimp only at this; omega
          rw [Finset.card_pair hne_i, Finset.sum_pair hne_i]
          rw [hW_le ⟨i.val - 1, by omega⟩ j (show i.val - 1 ≤ j.val by omega),
            hW_le ⟨i.val + 1, by omega⟩ j (show i.val + 1 ≤ j.val by omega),
            hW_lt i j hij]
          have hcast1 : ((i.val - 1 : ℕ) : ℝ) = x - 1 := by
            dsimp only [x]; rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]
          have hcast2 : ((i.val + 1 : ℕ) : ℝ) = x + 1 := by
            dsimp only [x]; push_cast; rfl
          rw [hcast1, hcast2]
          simp only [Nat.cast_ofNat]
          ring
      have hterm_y :
          (1 / ((pathGraph n).degree j : ℝ)) *
            (∑ w ∈ (pathGraph n).neighborFinset j, (W (i, w) - W (i, j))) ≤
          (1 / 2 : ℝ) * (barrierU M x (y + 1) + barrierU M x (y - 1) - 2 * barrierU M x y) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hjl : j.val + 1 = n
        · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (show j.val = n - 1 by omega)
          rw [hj_eq, pathGraph_nbr_last hn, Finset.card_singleton, Finset.sum_singleton]
          rw [hW_le i ⟨n - 2, by omega⟩ (show i.val ≤ n - 2 by omega),
            hW_lt i ⟨n - 1, by omega⟩ (show i.val < n - 1 by omega)]
          have hy_eq : y = ((n - 1 : ℕ) : ℝ) := by dsimp only [y]; congr 1; omega
          have hy_sub : ((n - 2 : ℕ) : ℝ) = y - 1 := by
            rw [hy_eq, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
            push_cast; ring
          have hy_add : y + 1 = (n : ℝ) := by
            rw [hy_eq, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
          rw [hy_sub, ← hy_eq]
          simp only [Nat.cast_one, div_one, one_mul]
          have hy_ge2 : (2 : ℝ) ≤ y := by dsimp only [y]; exact_mod_cast hj2
          have hxy_lt : x < y := by dsimp only [x, y]; exact_mod_cast hij
          have hmono := barrierU_mono_y hn (x := x) (y₁ := y - 1) (y₂ := y + 1)
            (by positivity) (by linarith) (by linarith) (by linarith [hy_add]) (by linarith)
          linarith
        · rw [pathGraph_nbr_mid j (by omega) (by omega)]
          have hne_j : (⟨j.val - 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
            intro h; have := congr_arg Fin.val h; dsimp only at this; omega
          rw [Finset.card_pair hne_j, Finset.sum_pair hne_j]
          rw [hW_le i ⟨j.val - 1, by omega⟩ (show i.val ≤ j.val - 1 by omega),
            hW_le i ⟨j.val + 1, by omega⟩ (show i.val ≤ j.val + 1 by omega),
            hW_lt i j hij]
          have hcast1 : ((j.val - 1 : ℕ) : ℝ) = y - 1 := by
            dsimp only [y]; rw [Nat.cast_sub (by omega : 1 ≤ j.val), Nat.cast_one]
          have hcast2 : ((j.val + 1 : ℕ) : ℝ) = y + 1 := by
            dsimp only [y]; push_cast; rfl
          rw [hcast1, hcast2]
          simp only [Nat.cast_ofNat]
          linarith
      unfold walkGenerator
      have hxy_lt : x < y := by dsimp only [x, y]; exact_mod_cast hij
      have hy_ge2 : (2 : ℝ) ≤ y := by dsimp only [y]; exact_mod_cast hj2
      have hlap := barrierU_laplacian_le hM_pos (x := x) (y := y)
        (by positivity) hxy_lt hy_ge2
      linarith
  have hconn := pathGraph_connected hn
  have hcard : 2 ≤ Fintype.card (Fin n) := by simp; omega
  have hbound01 : h (⟨0, by omega⟩, ⟨1, by omega⟩) ≤ W (⟨0, by omega⟩, ⟨1, by omega⟩) / (1 / 2) :=
    lyapunov_upper_bound hconn hcard hh (by norm_num) (fun u => by simp [W])
      (fun i j hij => by linarith [hW_gen i j hij]) ⟨0, by omega⟩ ⟨1, by omega⟩
  have hr0 : returnTime (pathGraph n) h ⟨0, by omega⟩ =
      1 / 2 + h (⟨0, by omega⟩, ⟨1, by omega⟩) := by
    unfold returnTime
    rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph_nbr_zero hn,
      Finset.card_singleton, Finset.sum_singleton]
    simp
  rw [hr0, hW_lt ⟨0, by omega⟩ ⟨1, by omega⟩ (show (0 : ℕ) < 1 by norm_num)] at *
  have hW01 : barrierU M ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) =
      (1 / Real.pi) * Real.log (100 * (n : ℝ) ^ 2) - 1 / 2 := by
    unfold barrierU
    simp only [Nat.cast_zero, Nat.cast_one, sq, mul_zero, sub_zero, zero_add, mul_one,
      Real.arctan_zero, div_one]
    dsimp only [M]; ring
  rw [hW01] at hbound01
  have hlog_split : Real.log (100 * (n : ℝ) ^ 2) = Real.log 100 + 2 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  rw [hlog_split] at hbound01
  have hlog100 : Real.log 100 < 5 := by
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he5 : (100 : ℝ) < Real.exp 5 := by
      calc (100 : ℝ) < (2.7 : ℝ) ^ 5 := by norm_num
        _ < (Real.exp 1) ^ 5 := by gcongr
        _ = Real.exp ((5 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 5).symm
        _ = Real.exp 5 := by norm_num
    rw [← Real.log_exp 5]
    exact Real.log_lt_log (by norm_num) he5
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have h48 : (4 / Real.pi) * Real.log (n : ℝ) ≤ (8 / Real.pi) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hpi0)) hlogn_nn
  have hconst : (2 / Real.pi) * Real.log 100 < 10 := by
    have h1 : (2 / Real.pi) * Real.log 100 < (2 / Real.pi) * 5 :=
      mul_lt_mul_of_pos_left hlog100 (by positivity)
    have h2 : (2 / Real.pi) * 5 < 10 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hpi0]
      linarith
    linarith
  have hdiv2 : ((1 / Real.pi) * (Real.log 100 + 2 * Real.log (n : ℝ)) - 1 / 2) / (1 / 2) =
      (2 / Real.pi) * Real.log 100 + (4 / Real.pi) * Real.log (n : ℝ) - 1 := by ring
  rw [hdiv2] at hbound01
  linarith

private lemma refute_linear_lower_bound {c : ℝ} (hc : 0 < c) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (h : Fin n × Fin n → ℝ),
      IsMeetingTime (pathGraph n) h ∧
      returnTime (pathGraph n) h ⟨0, by omega⟩ < c * (n : ℝ) := by
  let n : ℕ := max 2 (Nat.ceil ((18 / c) ^ 2))
  have hn : 2 ≤ n := le_max_left 2 _
  have hconn := pathGraph_connected hn
  have hcard : 2 ≤ Fintype.card (Fin n) := by simp; omega
  obtain ⟨h, hh⟩ := meetingTime_exists hconn hcard
  refine ⟨n, hn, h, hh, ?_⟩
  have hup := pathGraph_returnTime_upper hn hh
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt (le_of_lt hn_pos)]
      rw [Real.log_pow]
      push_cast; rfl
    have h2 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have h8pi : 8 / Real.pi < 3 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hbound1 : 1 / 2 + (8 / Real.pi) * Real.log (n : ℝ) + 10 ≤ 17 * Real.sqrt (n : ℝ) := by
    have h1 : (8 / Real.pi) * Real.log (n : ℝ) ≤ 3 * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_of_lt h8pi) hlog_nn
    linarith
  have hsqrt_ge : 18 / c ≤ Real.sqrt (n : ℝ) := by
    have hceil_nat : Nat.ceil ((18 / c) ^ 2) ≤ n := le_max_right 2 _
    have hceil : (18 / c) ^ 2 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_nat)
    calc 18 / c = Real.sqrt ((18 / c) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hceil
  have hbound2 : 17 * Real.sqrt (n : ℝ) < c * (n : ℝ) := by
    have h1 : 18 ≤ c * Real.sqrt (n : ℝ) := by
      rw [mul_comm]; exact (div_le_iff₀ hc).mp hsqrt_ge
    have h2 : 18 * Real.sqrt (n : ℝ) ≤ c * (Real.sqrt (n : ℝ)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (le_of_lt hn_pos)] at h2
    linarith
  linarith

end OMA.P_mo_385453

open OMA.S_mo_385453 OMA.P_mo_385453 in
theorem OMA.solution : type_of% @OMA.S_mo_385453.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ G _ hconn hcard
    refine ⟨max_principle hconn hcard, ?_, fun h hh =>
      ⟨meetingTime_nonneg hconn hcard hh,
       meetingTime_symm hconn hcard hh,
       returnTime_ge_one hconn hcard hh,
       kac_diagonal_identity hconn hcard hh,
       fun d hd => stationary_avg_and_max_ge hconn hcard hh hd⟩⟩
    obtain ⟨h, hh⟩ := meetingTime_exists hconn hcard
    exact ⟨h, hh, fun h' hh' => meetingTime_unique hconn hcard hh' hh⟩
  · intro n hn
    exact ⟨cycleGraph_connected hn, cycleGraph_degree hn,
      fun h hh x => cycleGraph_returnTime hn hh x⟩
  · intro n hn
    exact ⟨pathGraph_connected hn, pathGraph_degree_le_two hn,
      fun h hh => pathGraph_returnTime_upper hn hh⟩
  · intro c hc
    exact refute_linear_lower_bound hc
