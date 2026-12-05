import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9
import Mathlib

/-! Cancel one site along an equilibrium-preserving strength pencil and bound sample loss. -/

/- Double counting for deleting one coordinate from a finite rank certificate. -/

namespace OMA.MaxwellRankDeletion

/-- Some deletion preserves at least the average number of samples certified
by at most `k` marked coordinates. -/
theorem exists_unmarked_deletion {X J : Type*} [DecidableEq J] (T : Finset X) (D : Finset J)
    (hD : D.Nonempty) (marked : X → Finset J) (k : ℕ)
    (hmarked : ∀ x ∈ T, (marked x).card ≤ k) :
    ∃ j ∈ D, (D.card - k) * T.card ≤
      D.card * (T.filter fun x => j ∉ marked x).card := by
  classical
  let C (j : J) := (T.filter fun x => j ∉ marked x).card
  have hCount : T.card * (D.card - k) ≤ ∑ j ∈ D, C j := by
    calc
      T.card * (D.card - k) = ∑ _x ∈ T, (D.card - k) := by simp
      _ ≤ ∑ x ∈ T, (D.filter fun j => j ∉ marked x).card := by
        apply Finset.sum_le_sum
        intro x hx
        have hp : (D.filter fun j => j ∈ marked x).card ≤ k :=
          (Finset.card_le_card (fun j hj => (Finset.mem_filter.mp hj).2)).trans (hmarked x hx)
        have hsum := Finset.card_filter_add_card_filter_not (s := D) (fun j => j ∈ marked x)
        omega
      _ = ∑ x ∈ T, ∑ j ∈ D, if j ∉ marked x then (1 : ℕ) else 0 := by
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_boole _ _).symm
      _ = ∑ j ∈ D, ∑ x ∈ T, if j ∉ marked x then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ j ∈ D, C j := by
        exact Finset.sum_congr rfl fun j _ => Finset.sum_boole _ _
  by_contra! hn
  have hlt : (∑ j ∈ D, D.card * C j) <
      ∑ _j ∈ D, (D.card - k) * T.card :=
    Finset.sum_lt_sum_of_nonempty hD (fun j hj => hn j hj)
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hlt
  apply hlt.not_ge
  apply Nat.mul_le_mul_left
  exact (Nat.mul_comm _ _).le.trans hCount

/-- If at least half the coordinates are free, a loss of three per free
coordinate yields a loss of at most six per original coordinate. -/
theorem deletion_loss_six {n d samples kept : ℕ} (hd : 3 ≤ d)
    (hfree : n ≤ 2 * d) (hkeep : (d - 3) * samples ≤ d * kept) :
    (n - 6) * samples ≤ n * kept := by
  have hscale : d * (n - 6) ≤ n * (d - 3) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm d n]
    exact Nat.sub_le_sub_left (by omega) _
  have hp : 0 < d := by omega
  exact Nat.le_of_mul_le_mul_left (c := d) (by
    calc
      d * ((n - 6) * samples) = (d * (n - 6)) * samples := by ring
      _ ≤ (n * (d - 3)) * samples := Nat.mul_le_mul_right _ hscale
      _ = n * ((d - 3) * samples) := by ring
      _ ≤ n * (d * kept) := Nat.mul_le_mul_left _ hkeep
      _ = d * (n * kept) := by ring) hp

end OMA.MaxwellRankDeletion

/- Force and Hessian along a linear variation of Coulomb strengths. -/

namespace OMA.MaxwellPencilJets

open Arxiv.«2607.27197» Filter Set InnerProductSpace
open scoped Gradient Topology ContDiff

abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def hessianMap (f : E → ℝ) (x : E) : E →ₗ[ℝ] E :=
  (toDual ℝ E).symm.toLinearEquiv.toLinearMap.comp (fderiv ℝ (fderiv ℝ f) x).toLinearMap

theorem hessian_det_iff (f : E → ℝ) (x : E) :
    HasNondegenerateHessianAt f x ↔ LinearMap.det (hessianMap f x) ≠ 0 := by
  classical
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
  change (∀ v : E, v ≠ 0 → ∃ w : E, iteratedFDeriv ℝ 2 f x ![v,w] ≠ 0) ↔ _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h v hv
    by_contra hne
    obtain ⟨w,hw⟩ := h v hne
    change (toDual ℝ E).symm ((fderiv ℝ (fderiv ℝ f) x) v) = 0 at hv
    have hz := (toDual ℝ E).symm.injective (hv.trans (map_zero _).symm)
    exact hw (by rw [hz]; rfl)
  · intro h v hv
    by_contra! h0
    apply hv
    apply h
    change (toDual ℝ E).symm ((fderiv ℝ (fderiv ℝ f) x) v) = 0
    have hz : (fderiv ℝ (fderiv ℝ f) x) v = 0 := by ext w; exact h0 w
    rw [hz,map_zero]

private theorem smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {x : E} (hx : x ∉ range a) (m : ℕ∞ω) :
    ContDiffAt ℝ m (potential q a) x := by
  unfold potential
  apply ContDiffAt.sum
  intro i _
  have hi : x - a i ≠ 0 := sub_ne_zero.mpr (fun h => hx ⟨i, h.symm⟩)
  have hn : ContDiffAt ℝ m (fun y : E => ‖y - a i‖) x :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ hi
  have hd : ContDiffAt ℝ m (fun y : E => ‖y - a i‖⁻¹) x :=
    hn.inv (norm_ne_zero_iff.mpr hi)
  simpa only [div_eq_mul_inv, dist_eq_norm] using (contDiffAt_const (c := q i)).mul hd

private theorem potential_pencil {n : ℕ} (q v : Fin n → ℝ) (a : Fin n → E) (t : ℝ) :
    potential (fun i => q i - t * v i) a = potential q a - t • potential v a := by
  funext x
  simp only [potential, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    sub_div, Finset.sum_sub_distrib, mul_div_assoc]

private theorem derivative_pencil {n : ℕ} (q v : Fin n → ℝ) (a : Fin n → E) (t : ℝ)
    {x : E} (hx : x ∉ range a) :
    fderiv ℝ (potential (fun i => q i - t * v i) a) x =
      fderiv ℝ (potential q a) x - t • fderiv ℝ (potential v a) x := by
  have hq := (smooth q a hx 1).differentiableAt one_ne_zero
  have hv := (smooth v a hx 1).differentiableAt one_ne_zero
  rw [potential_pencil, fderiv_sub hq (hv.const_smul _), fderiv_const_smul hv]

theorem common_equilibrium {n : ℕ} (q v : Fin n → ℝ) (a : Fin n → E) (t : ℝ)
    {x : E} (hq : x ∈ equilibria q a) (hv : x ∈ equilibria v a) :
    x ∈ equilibria (fun i => q i - t * v i) a := by
  refine ⟨hq.1, ?_⟩
  apply (toDual ℝ E).injective
  rw [toDual_gradient, map_zero, derivative_pencil q v a t hq.1,
    ← toDual_gradient, ← toDual_gradient, hq.2, hv.2]
  simp

theorem hessian_pencil {n : ℕ} (q v : Fin n → ℝ) (a : Fin n → E) (t : ℝ)
    {x : E} (hx : x ∉ range a) :
    hessianMap (potential (fun i => q i - t * v i) a) x =
      hessianMap (potential q a) x - t • hessianMap (potential v a) x := by
  have diff (p : Fin n → ℝ) : DifferentiableAt ℝ (fderiv ℝ (potential p a)) x :=
    ((smooth p a hx 2).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hnear : fderiv ℝ (potential (fun i => q i - t * v i) a) =ᶠ[𝓝 x]
      (fderiv ℝ (potential q a) - t • fderiv ℝ (potential v a)) := by
    filter_upwards [(Set.finite_range a).isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact derivative_pencil q v a t hy
  unfold hessianMap
  rw [hnear.fderiv_eq, fderiv_sub (diff q) ((diff v).const_smul _), fderiv_const_smul (diff v)]
  apply LinearMap.ext
  intro z
  change (toDual ℝ E).symm (_ - t • _) = _ - t • _
  rw [map_sub,map_smul]
  rfl

end OMA.MaxwellPencilJets

/- A three-dimensional determinant pencil has at most three singular parameters. -/

open Matrix Polynomial
open scoped Polynomial
noncomputable section
namespace OMA.MaxwellHessianPencil

abbrev M := Matrix (Fin 3) (Fin 3) ℝ

def pencil (A B : M) : ℝ[X] :=
  Matrix.det ((Polynomial.X : ℝ[X]) • (-B).map Polynomial.C + A.map Polynomial.C)

lemma eval_pencil (A B : M) (t : ℝ) :
    (pencil A B).eval t = (A - t • B).det := by
  unfold pencil
  change (Polynomial.evalRingHom t) (Matrix.det _) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem singular_parameters_card (A B : M) (hA : A.det ≠ 0) (S : Finset ℝ)
    (hS : ∀ t ∈ S, (A - t • B).det = 0) : S.card ≤ 3 := by
  classical
  have hp : pencil A B ≠ 0 := by
    intro h
    have hzero := congrArg (fun p : ℝ[X] => p.eval 0) h
    apply hA
    simpa [eval_pencil] using hzero
  have hdegree : (pencil A B).natDegree ≤ 3 := by
    simpa [pencil] using Polynomial.natDegree_det_X_add_C_le (-B) A
  by_contra hn
  have hc : (pencil A B).natDegree < Fintype.card S := by
    simpa using lt_of_le_of_lt hdegree (Nat.lt_of_not_ge hn)
  have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (pencil A B)
    (fun i j h => Subtype.ext h) (fun x => by rw [eval_pencil]; exact hS x x.property) hc
  exact hp hzero

end OMA.MaxwellHessianPencil

/- Drop vanishing charges without changing the potential or a pole-free Morse sample. -/

namespace OMA.MaxwellRemoveZeroSites

open Arxiv.«2607.27197»
open scoped BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The original nonzero support gives an array on fewer sites, with exactly
the same potential and all the original sample equilibria. -/
theorem remove_zero_site {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hzero : ∃ i, q i = 0) (hnonzero : ∃ i, q i ≠ 0)
    (T : Finset E) (hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria q a) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (b : Fin m → E), 0 < m ∧ m < n ∧
      Function.Injective b ∧ (∀ i, p i ≠ 0) ∧
      potential p b = potential q a ∧
      ∀ x ∈ T, x ∈ nondegenerateEquilibria p b := by
  classical
  let I := {i : Fin n // q i ≠ 0}
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let p (i : Fin m) := q (e i).val
  let b (i : Fin m) := a (e i).val
  obtain ⟨j, hj⟩ := hnonzero
  let : Nonempty I := ⟨⟨j, hj⟩⟩
  have hm : 0 < m := Fintype.card_pos
  obtain ⟨k, hk⟩ := hzero
  have hlt : m < n := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_subtype_lt (p := fun i : Fin n => q i ≠ 0) (x := k) (not_not_intro hk))
  have hV : potential p b = potential q a := by
    funext x
    change (∑ i : Fin m, q (e i).val / dist x (a (e i).val)) = ∑ i : Fin n, q i / dist x (a i)
    calc
      _ = ∑ i : I, q i.val / dist x (a i.val) := Equiv.sum_comp e _
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => q i ≠ 0), q i / dist x (a i) :=
        by simpa only [Finset.subtype_univ] using
          (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
            (p := fun i : Fin n => q i ≠ 0) (fun i => q i / dist x (a i)))
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : q i = 0 <;> simp [hi]
  refine ⟨m, p, b, hm, hlt, ha.comp (Subtype.val_injective.comp e.injective),
    fun i => (e i).property, hV, ?_⟩
  intro x hx
  obtain ⟨⟨hxoff, hxgrad⟩, hxhess⟩ := hT x hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩
    exact hxoff ⟨(e i).val, hi⟩
  · rw [hV]
    exact hxgrad
  · rw [hV]
    exact hxhess

/-- Even if a degenerate deletion annihilates every strength, an empty sample
can be transferred to a one-site array. A nonempty Morse sample rules out
that situation automatically. -/
theorem shrink_sample {n : ℕ} (hn : 1 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hzero : ∃ i, q i = 0)
    (T : Finset E) (hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria q a) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (b : Fin m → E), 0 < m ∧ m < n ∧
      Function.Injective b ∧ (∀ i, p i ≠ 0) ∧
      ∀ x ∈ T, x ∈ nondegenerateEquilibria p b := by
  by_cases hq : ∃ i, q i ≠ 0
  · obtain ⟨m, p, b, hm, hlt, hb, hp, _, hS⟩ := remove_zero_site q a ha hzero hq T hT
    exact ⟨m, p, b, hm, hlt, hb, hp, hS⟩
  · have hconst : potential q a = 0 := by
      funext x
      have hq0 (i : Fin n) : q i = 0 := by simpa using fun h => hq ⟨i, h⟩
      simp [potential, hq0]
    refine ⟨1, fun _ => 1, fun _ => 0, by decide, hn, ?_, fun _ => one_ne_zero, ?_⟩
    · exact fun _ _ _ => Subsingleton.elim _ _
    · intro x hx
      obtain ⟨_, hhess⟩ := hT x hx
      rw [hconst] at hhess
      obtain ⟨w, hw⟩ := hhess (EuclideanSpace.single 0 (1 : ℝ))
        (by intro hz; have := congrArg norm hz; simp at this)
      exact (hw (by simp)).elim

end OMA.MaxwellRemoveZeroSites

/- Select a cancellation parameter and delete all sites with zero strength. -/

namespace OMA.MaxwellR9H2

open Arxiv.«2607.27197»
open OMA.MaxwellPencilJets OMA.MaxwellRankDeletion

/-- At most three indices in an injective parameter sample make the
three-dimensional linear-map pencil singular. -/
private theorem bad_indices {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (time : ι → ℝ) (hTime : Set.InjOn time (J : Set ι))
    (A B : E →ₗ[ℝ] E) (hA : LinearMap.det A ≠ 0) :
    (J.filter fun i => LinearMap.det (A - time i • B) = 0).card ≤ 3 := by
  classical
  let s := J.filter fun i => LinearMap.det (A - time i • B) = 0
  let basis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hinj : Set.InjOn time (s : Set ι) := by
    intro i hi j hj hij
    exact hTime ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1)
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1) hij
  have hcard : (s.image time).card = s.card := Finset.card_image_of_injOn hinj
  rw [← hcard]
  apply OMA.MaxwellHessianPencil.singular_parameters_card
    (LinearMap.toMatrix basis basis A) (LinearMap.toMatrix basis basis B)
  · rwa [LinearMap.det_toMatrix]
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    have hzero := (Finset.mem_filter.mp hi).2
    rw [← map_smul, ← map_sub, LinearMap.det_toMatrix]
    exact hzero

theorem rank_deletion :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9.H2 := by
  classical
  intro n hn q a ha hq T hT
  rintro ⟨v, J, hvT, hJsize, hv, htimes⟩
  let time (i : Fin n) := q i / v i
  let A (x : E) := hessianMap (potential q a) x
  let B (x : E) := hessianMap (potential v a) x
  let marked (x : E) := J.filter fun i => LinearMap.det (A x - time i • B x) = 0
  have hmarked : ∀ x ∈ T, (marked x).card ≤ 3 := by
    intro x hx
    exact bad_indices J time htimes (A x) (B x) ((hessian_det_iff _ _).mp (hT x hx).2)
  have hJnonempty : J.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hkeep⟩ := exists_unmarked_deletion T J hJnonempty marked 3 hmarked
  let p₀ (j : Fin n) := q j - time i * v j
  let S := T.filter fun x => i ∉ marked x
  have hS : ∀ x ∈ S, x ∈ nondegenerateEquilibria p₀ a := by
    intro x hx
    obtain ⟨hxT, hxGood⟩ := Finset.mem_filter.mp hx
    have he := (hT x hxT).1
    refine ⟨common_equilibrium q v a (time i) he (hvT x hxT), ?_⟩
    apply (hessian_det_iff _ _).mpr
    rw [show hessianMap (potential p₀ a) x = A x - time i • B x from
      hessian_pencil q v a (time i) he.1]
    exact fun hzero => hxGood (Finset.mem_filter.mpr ⟨hi, hzero⟩)
  have hzero : ∃ j, p₀ j = 0 := by
    refine ⟨i, ?_⟩
    simp only [p₀, time, div_mul_cancel₀ _ (hv i hi), sub_self]
  obtain ⟨m, p, b, hm, hmn, hb, hp, hS'⟩ :=
    OMA.MaxwellRemoveZeroSites.shrink_sample (by omega : 1 < n) p₀ a ha hzero S hS
  refine ⟨m, p, b, S, hm, hmn, hb, hp, hS', ?_⟩
  exact deletion_loss_six (by omega : 3 ≤ J.card) hJsize hkeep

end OMA.MaxwellR9H2

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9.H2 :=
  OMA.MaxwellR9H2.rank_deletion
