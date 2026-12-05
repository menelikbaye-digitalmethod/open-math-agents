import OMAStatements.S_arxiv_2009_08444

/-!
The bound uses Shulga's argument on the parity classes of best approximations
(https://arxiv.org/abs/2608.01443, Sections 3 and 5). For repeated orbit points,
subtracting a period preserves the torus distance and gives a smaller offset.
-/

namespace Proof_S_arxiv_2009_08444

open OMA.S_arxiv_2009_08444
open scoped BigOperators

private abbrev V := Fin 3 → ℝ
private abbrev Z := Fin 3 → ℤ
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable def lattice (A : Mat) : Z →+ V where
  toFun z := A.mulVec (fun i => (z i : ℝ))
  map_zero' := by
    have hz : (fun i : Fin 3 => ((0 : Z) i : ℝ)) = (0 : V) := by ext i; simp
    rw [hz, Matrix.mulVec_zero]
  map_add' z w := by
    rw [← Matrix.mulVec_add]
    congr 1
    ext i
    simp

private lemma norm_toLp (v : V) : ‖(WithLp.toLp 2 v : E)‖ = euclidNorm v := by
  simp [EuclideanSpace.norm_eq, euclidNorm, Real.norm_eq_abs, sq_abs]

private lemma torus_as_inf (A : Mat) (v : V) :
    torusDist A v = sInf (Set.range fun z : Z => ‖(WithLp.toLp 2 (v - lattice A z) : E)‖) := by
  simp only [torusDist, norm_toLp, lattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk]

private lemma torus_nonneg (A : Mat) (v : V) : 0 ≤ torusDist A v := by
  rw [torus_as_inf]
  exact le_csInf (Set.range_nonempty _) (fun _ ⟨_, hz⟩ => hz ▸ norm_nonneg _)

private lemma torus_le (A : Mat) (v : V) (z : Z) :
    torusDist A v ≤ ‖(WithLp.toLp 2 (v - lattice A z) : E)‖ := by
  rw [torus_as_inf]
  exact csInf_le ⟨0, fun _ ⟨_, hz⟩ => hz ▸ norm_nonneg _⟩ (Set.mem_range_self z)

private lemma lattice_closed (A : Mat) (hA : IsUnit A.det) :
    IsClosed (Set.range fun z : Z => (WithLp.toLp 2 (lattice A z) : E)) := by
  let B : Mat := A⁻¹
  have hBA : ∀ v : V, B.mulVec (A.mulVec v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, A.nonsing_inv_mul hA, Matrix.one_mulVec]
  have hAB : ∀ v : V, A.mulVec (B.mulVec v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv hA, Matrix.one_mulVec]
  have heq : (Set.range fun z : Z => (WithLp.toLp 2 (lattice A z) : E)) =
      ⋂ i, (fun x : E => B.mulVec x.ofLp i) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨z, rfl⟩ i
      exact ⟨z i, by
        change (z i : ℝ) = B.mulVec (A.mulVec (fun j => (z j : ℝ))) i
        rw [hBA]⟩
    · intro hx
      choose z hz using hx
      have hz' : (fun i => (z i : ℝ)) = B.mulVec x.ofLp := funext hz
      change ∃ z : Z, WithLp.toLp 2 (A.mulVec (fun i => (z i : ℝ))) = x
      exact ⟨z, by rw [hz', hAB, WithLp.toLp_ofLp]⟩
  rw [heq]
  apply isClosed_iInter
  intro i
  apply Real.isClosed_range_intCast.preimage
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).add
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1))).add
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))

private lemma torus_attain (A : Mat) (hA : IsUnit A.det) (v : V) :
    ∃ z : Z, torusDist A v = ‖(WithLp.toLp 2 (v - lattice A z) : E)‖ := by
  let L : Set E := Set.range fun z : Z => WithLp.toLp 2 (lattice A z)
  obtain ⟨y, ⟨z, rfl⟩, hz⟩ :=
    (lattice_closed A hA).exists_infDist_eq_dist (Set.range_nonempty _) (WithLp.toLp 2 v : E)
  refine ⟨z, le_antisymm (torus_le A v z) ?_⟩
  rw [torus_as_inf]
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨w, rfl⟩
  simpa only [dist_eq_norm, ← WithLp.toLp_sub, hz] using
    (Metric.infDist_le_dist_of_mem (x := (WithLp.toLp 2 v : E))
      (Set.mem_range_self w : (WithLp.toLp 2 (lattice A w) : E) ∈ L))

private lemma torus_zero (A : Mat) : torusDist A (0 : V) = 0 :=
  le_antisymm (by simpa using torus_le A (0 : V) (0 : Z)) (torus_nonneg A 0)

private lemma torus_add_lattice (A : Mat) (v : V) (z : Z) :
    torusDist A (v + lattice A z) = torusDist A v := by
  rw [torus_as_inf, torus_as_inf]
  congr 1
  ext d
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w - z, by dsimp only; rw [map_sub]; congr 2; abel⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w + z, by dsimp only; rw [map_add]; congr 2; abel⟩

private lemma torus_neg (A : Mat) (v : V) : torusDist A (-v) = torusDist A v := by
  rw [torus_as_inf, torus_as_inf]
  congr 1
  ext d
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨-w, ?_⟩
    dsimp only
    rw [map_neg, show v - -lattice A w = -(-v - lattice A w) by abel,
      WithLp.toLp_neg, norm_neg]
  · rintro ⟨w, rfl⟩
    refine ⟨-w, ?_⟩
    dsimp only
    rw [map_neg]
    rw [show -v - -lattice A w = -(v - lattice A w) by abel, WithLp.toLp_neg, norm_neg]

private noncomputable def rho (A : Mat) (α : V) (q : ℕ) : ℝ :=
  torusDist A ((q : ℝ) • α)

private lemma rho_zero (A : Mat) (α : V) : rho A α 0 = 0 := by
  simp [rho, torus_zero]

private lemma rho_sub_period {A : Mat} (hA : IsUnit A.det) {α : V} {p q : ℕ}
    (hp : rho A α p = 0) (hpq : p ≤ q) : rho A α q = rho A α (q - p) := by
  obtain ⟨z, hz⟩ := torus_attain A hA ((p : ℝ) • α)
  rw [← rho, hp, eq_comm, norm_eq_zero] at hz
  have hz' : (p : ℝ) • α = lattice A z := by
    have h := congrArg WithLp.ofLp hz
    exact sub_eq_zero.mp (by simpa only [WithLp.ofLp_toLp, WithLp.ofLp_zero] using h)
  rw [rho, rho, Nat.cast_sub hpq, sub_smul, hz']
  simpa only [map_neg, ← sub_eq_add_neg] using torus_add_lattice A ((q : ℝ) • α) (-z) |>.symm

private def Record (A : Mat) (α : V) (q : ℕ) : Prop :=
  0 < q ∧ 0 < rho A α q ∧ ∀ p, 0 < p → p < q → rho A α q < rho A α p

private abbrev Coeff := ℤ × Z
private abbrev Parity := ZMod 2 × (Fin 3 → ZMod 2)

private def parity : Coeff →+ Parity where
  toFun u := ((u.1 : ZMod 2), fun i => (u.2 i : ZMod 2))
  map_zero' := by ext <;> simp
  map_add' u v := by ext <;> simp

private lemma parity_double (a : Parity) : a + a = 0 := by
  have h (x : ZMod 2) : x + x = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  exact Prod.ext (h a.1) (funext fun i => h (a.2 i))

private lemma parity_neg (a : Parity) : -a = a :=
  neg_eq_of_add_eq_zero_left (parity_double a)

private lemma even_coeff (u : Coeff) (hu : parity u = 0) :
    ∃ v : Coeff, (2 : ℕ) • v = u := by
  have h₁ : (u.1 : ZMod 2) = 0 := congrArg Prod.fst hu
  have h₂ (i : Fin 3) : (u.2 i : ZMod 2) = 0 := congrFun (congrArg Prod.snd hu) i
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u.1 2).mp h₁
  choose z hz using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (u.2 i) 2).mp (h₂ i)
  refine ⟨(a, z), Prod.ext ?_ (funext fun i => ?_)⟩
  · change (2 : ℤ) * a = u.1
    simpa using ha.symm
  · change (2 : ℤ) * z i = u.2 i
    simpa using (hz i).symm

private noncomputable def errorVec (A : Mat) (α : V) : Coeff →+ E where
  toFun u := WithLp.toLp 2 ((u.1 : ℝ) • α - lattice A u.2)
  map_zero' := by simp
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, add_smul, map_add, WithLp.toLp_sub,
      WithLp.toLp_add]
    abel

private lemma rho_attain (A : Mat) (hA : IsUnit A.det) (α : V) (q : ℕ) :
    ∃ z : Z, ‖errorVec A α ((q : ℤ), z)‖ = rho A α q := by
  obtain ⟨z, hz⟩ := torus_attain A hA ((q : ℝ) • α)
  refine ⟨z, ?_⟩
  simpa [errorVec, rho] using hz.symm

private lemma lower_of_even {A : Mat} {α : V} {u : Coeff} {q : ℕ}
    (hq : Record A α q) (hu : parity u = 0) (hpos : 0 < u.1)
    (hlt : u.1 < 2 * (q : ℤ)) : 2 * rho A α q < ‖errorVec A α u‖ := by
  obtain ⟨v, hv⟩ := even_coeff u hu
  have hv₁ : (2 : ℤ) * v.1 = u.1 := congrArg Prod.fst hv
  have hvpos : 0 < v.1 := by omega
  have hcast : (v.1.toNat : ℤ) = v.1 := Int.toNat_of_nonneg hvpos.le
  have hvnat : 0 < v.1.toNat := by omega
  have hvlt : v.1.toNat < q := by omega
  have hle : rho A α v.1.toNat ≤ ‖errorVec A α v‖ := by
    have hreal : (v.1.toNat : ℝ) = (v.1 : ℝ) := by exact_mod_cast hcast
    simpa [rho, errorVec, hreal] using torus_le A ((v.1.toNat : ℝ) • α) v.2
  rw [← hv, map_nsmul, two_nsmul, ← two_smul ℝ (errorVec A α v), norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [hq.2.2 v.1.toNat hvnat hvlt]

private lemma norm_sq_coords (x : E) : ‖x‖ ^ 2 = ∑ i, (x.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma three_norm_identity (a b c : E) :
    ‖a + b - c‖ ^ 2 + ‖a - b + c‖ ^ 2 + ‖-a + b + c‖ ^ 2 + ‖a + b + c‖ ^ 2 =
      4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  simp only [norm_sq_coords, Fin.sum_univ_three, WithLp.ofLp_add, WithLp.ofLp_sub,
    WithLp.ofLp_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

private lemma sum_free_card (s : Finset Parity)
    (h : ∀ a ∈ s, ∀ b ∈ s, a + b ∉ s) : s.card ≤ 8 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  let t := s.image (a + ·)
  have hcard : t.card = s.card :=
    Finset.card_image_of_injOn (fun _ _ _ _ hxy => add_left_cancel hxy)
  have hdis : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro x hx hxt
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxt
    exact h a ha b hb hx
  have hle : (s ∪ t).card ≤ Fintype.card Parity := Finset.card_le_univ _
  have hsize : Fintype.card Parity = 16 := by
    simp [Parity, ZMod.card]
  rw [Finset.card_union_of_disjoint hdis, hcard, hsize] at hle
  omega

-- A record in this interval yields a nonzero parity class of an optimal integer representative.
-- Halving a combination of representatives rules out duplicate classes and sums of two classes.
private lemma card_records {A : Mat} (hA : IsUnit A.det) (α : V) (lo : ℕ) (s : Finset ℕ)
    (hs : ∀ q ∈ s, lo < q ∧ q < 2 * (lo + 1) ∧ Record A α q) : s.card ≤ 8 := by
  classical
  choose z hz using rho_attain A hA α
  let u (q : ℕ) : Coeff := ((q : ℤ), z q)
  let b (q : ℕ) : Parity := parity (u q)
  let x (q : ℕ) : E := errorVec A α (u q)
  have hx (q : ℕ) : ‖x q‖ = rho A α q := hz q
  have hnonzero (i : ℕ) (hi : i ∈ s) : b i ≠ 0 := by
    intro h
    have hi₀ := (hs i hi).2.2.1
    have hh := lower_of_even (hs i hi).2.2 h
      (show (0 : ℤ) < (i : ℤ) by omega) (show (i : ℤ) < 2 * (i : ℤ) by omega)
    change 2 * rho A α i < ‖x i‖ at hh
    rw [hx] at hh
    linarith [(hs i hi).2.2.2.1]
  have hordered (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) : b i ≠ b j := by
    intro h
    obtain ⟨hil, hiu, hir⟩ := hs i hi
    obtain ⟨hjl, hju, hjr⟩ := hs j hj
    have hp : parity (u j - u i) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr h.symm
    have hh := lower_of_even hir hp
      (show (0 : ℤ) < (j : ℤ) - (i : ℤ) by omega)
      (show (j : ℤ) - (i : ℤ) < 2 * (i : ℤ) by omega)
    rw [map_sub] at hh
    change 2 * rho A α i < ‖x j - x i‖ at hh
    have ht := norm_sub_le (x j) (x i)
    rw [hx, hx] at ht
    linarith [hjr.2.2 i hir.1 hij]
  have hinj : Set.InjOn b (s : Set ℕ) := by
    intro i hi j hj h
    rcases lt_trichotomy i j with hij | hij | hji
    · exact False.elim (hordered i j hi hj hij h)
    · exact hij
    · exact False.elim (hordered j i hj hi hji h.symm)
  have htriple (i j k : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
      (hij : i < j) (hjk : j < k) (hsum : b i + b j + b k = 0) : False := by
    obtain ⟨hil, hiu, hir⟩ := hs i hi
    obtain ⟨hjl, hju, hjr⟩ := hs j hj
    obtain ⟨hkl, hku, hkr⟩ := hs k hk
    have hp₁ : parity (u i + u j - u k) = 0 := by
      rw [map_sub, map_add, sub_eq_add_neg, parity_neg]
      exact hsum
    have hp₂ : parity (u i - u j + u k) = 0 := by
      rw [map_add, map_sub, sub_eq_add_neg, parity_neg]
      exact hsum
    have hp₃ : parity (-u i + u j + u k) = 0 := by
      rw [map_add, map_add, map_neg, parity_neg]
      exact hsum
    have h₁ := lower_of_even hir hp₁
      (show (0 : ℤ) < (i : ℤ) + j - k by omega)
      (show (i : ℤ) + j - k < 2 * (i : ℤ) by omega)
    have h₂ := lower_of_even hir hp₂
      (show (0 : ℤ) < (i : ℤ) - j + k by omega)
      (show (i : ℤ) - j + k < 2 * (i : ℤ) by omega)
    have h₃ := lower_of_even hkr hp₃
      (show (0 : ℤ) < -(i : ℤ) + j + k by omega)
      (show -(i : ℤ) + j + k < 2 * (k : ℤ) by omega)
    simp only [map_add, map_sub, map_neg] at h₁ h₂ h₃
    change 2 * rho A α i < ‖x i + x j - x k‖ at h₁
    change 2 * rho A α i < ‖x i - x j + x k‖ at h₂
    change 2 * rho A α k < ‖-x i + x j + x k‖ at h₃
    have hi₀ : 0 ≤ 2 * rho A α i := by linarith [hir.2.1]
    have hk₀ : 0 ≤ 2 * rho A α k := by linarith [hkr.2.1]
    have h₁' := (sq_lt_sq₀ hi₀ (norm_nonneg _)).mpr h₁
    have h₂' := (sq_lt_sq₀ hi₀ (norm_nonneg _)).mpr h₂
    have h₃' := (sq_lt_sq₀ hk₀ (norm_nonneg _)).mpr h₃
    have hj' := (sq_lt_sq₀ hjr.2.1.le hir.2.1.le).mpr (hjr.2.2 i hir.1 hij)
    have he := three_norm_identity (x i) (x j) (x k)
    rw [hx, hx, hx] at he
    nlinarith only [he, h₁', h₂', h₃', hj', sq_nonneg ‖x i + x j + x k‖]
  have hfree : ∀ a ∈ s.image b, ∀ c ∈ s.image b, a + c ∉ s.image b := by
    intro a ha c hc hac
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hac
    have hsum : b i + b j + b k = 0 := by rw [← heq, parity_double]
    have hij : i ≠ j := by
      rintro rfl
      exact hnonzero k hk (heq.trans (parity_double _))
    have hik : i ≠ k := by
      rintro rfl
      exact hnonzero j hj (add_left_cancel (heq.symm.trans (add_zero (b i)).symm))
    have hjk : j ≠ k := by
      rintro rfl
      exact hnonzero i hi (add_right_cancel (heq.symm.trans (zero_add (b j)).symm))
    by_cases h₁ : i < j <;> by_cases h₂ : i < k <;> by_cases h₃ : j < k
    all_goals
      first
      | omega
      | exact htriple i j k hi hj hk (by omega) (by omega) hsum
      | exact htriple i k j hi hk hj (by omega) (by omega) (by
          simpa only [add_assoc, add_comm, add_left_comm] using hsum)
      | exact htriple j i k hj hi hk (by omega) (by omega) (by
          simpa only [add_assoc, add_comm, add_left_comm] using hsum)
      | exact htriple j k i hj hk hi (by omega) (by omega) (by
          simpa only [add_assoc, add_comm, add_left_comm] using hsum)
      | exact htriple k i j hk hi hj (by omega) (by omega) (by
          simpa only [add_assoc, add_comm, add_left_comm] using hsum)
      | exact htriple k j i hk hj hi (by omega) (by omega) (by
          simpa only [add_assoc, add_comm, add_left_comm] using hsum)
  rw [← Finset.card_image_of_injOn hinj]
  exact sum_free_card (s.image b) hfree

private noncomputable def positiveOffsets (A : Mat) (α : V) (K : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 K).filter fun q => 0 < rho A α q

private lemma mem_positiveOffsets {A : Mat} {α : V} {K q : ℕ} :
    q ∈ positiveOffsets A α K ↔ 0 < q ∧ q ≤ K ∧ 0 < rho A α q := by
  classical
  simp [positiveOffsets, Nat.succ_le_iff, and_assoc]

private noncomputable def prefixValue (A : Mat) (α : V) (K : ℕ) : ℝ :=
  sInf (rho A α '' (positiveOffsets A α K : Set ℕ))

private lemma prefixValue_le {A : Mat} {α : V} {K q : ℕ} (hq : q ∈ positiveOffsets A α K) :
    prefixValue A α K ≤ rho A α q := by
  unfold prefixValue
  apply csInf_le
  · exact ⟨0, fun _ ⟨p, _, hr⟩ => hr ▸ torus_nonneg A ((p : ℝ) • α)⟩
  · exact ⟨q, hq, rfl⟩

private lemma prefix_attain {A : Mat} {α : V} {K : ℕ}
    (hne : (positiveOffsets A α K).Nonempty) :
    ∃ q ∈ positiveOffsets A α K, rho A α q = prefixValue A α K := by
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image (positiveOffsets A α K) (rho A α) hne
  have hm : IsLeast (rho A α '' (positiveOffsets A α K : Set ℕ)) (rho A α q) := by
    refine ⟨⟨q, hq, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hmin p hp
  exact ⟨q, hq, hm.csInf_eq.symm⟩

-- An earlier zero offset is a period, so subtracting it would give an earlier minimizer.
private lemma prefix_record {A : Mat} (hA : IsUnit A.det) {α : V} {K : ℕ}
    (hne : (positiveOffsets A α K).Nonempty) :
    ∃ q ∈ positiveOffsets A α K, rho A α q = prefixValue A α K ∧ Record A α q := by
  classical
  have hex := prefix_attain hne
  let q := Nat.find hex
  have hq : q ∈ positiveOffsets A α K ∧ rho A α q = prefixValue A α K := Nat.find_spec hex
  obtain ⟨hq₀, hqK, hqpos⟩ := mem_positiveOffsets.mp hq.1
  refine ⟨q, hq.1, hq.2, hq₀, hqpos, ?_⟩
  intro p hp hpq
  by_contra! h
  by_cases hpos : 0 < rho A α p
  · have hp' : p ∈ positiveOffsets A α K := mem_positiveOffsets.mpr ⟨hp, by omega, hpos⟩
    have heq : rho A α p = prefixValue A α K :=
      le_antisymm (h.trans_eq hq.2) (prefixValue_le hp')
    exact Nat.find_min hex hpq ⟨hp', heq⟩
  · have hp₀ : rho A α p = 0 :=
      le_antisymm (le_of_not_gt hpos) (torus_nonneg A ((p : ℝ) • α))
    have hper : rho A α q = rho A α (q - p) := rho_sub_period hA hp₀ hpq.le
    have hp' : q - p ∈ positiveOffsets A α K :=
      mem_positiveOffsets.mpr ⟨by omega, by omega, hper ▸ hqpos⟩
    exact Nat.find_min hex (show q - p < q by omega) ⟨hp', hper.symm.trans hq.2⟩

private lemma forward_offset (A : Mat) (α : V) {m n : ℕ} (h : n ≤ m) :
    torusDist A (((m : ℝ) - n) • α) = rho A α (m - n) := by
  rw [rho, Nat.cast_sub h]

private lemma backward_offset (A : Mat) (α : V) {m n : ℕ} (h : m ≤ n) :
    torusDist A (((m : ℝ) - n) • α) = rho A α (n - m) := by
  rw [rho, Nat.cast_sub h, ← neg_sub (n : ℝ) (m : ℝ), neg_smul, torus_neg]

private lemma offsets_set (A : Mat) (α : V) {N n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    {r : ℝ | ∃ m ∈ Finset.Icc 1 N, r = torusDist A (((m : ℝ) - n) • α) ∧ 0 < r} =
      rho A α '' (positiveOffsets A α (max (n - 1) (N - n)) : Set ℕ) := by
  obtain ⟨hn₁, hnN⟩ := Finset.mem_Icc.mp hn
  ext r
  constructor
  · rintro ⟨m, hm, rfl, hp⟩
    obtain ⟨hm₁, hmN⟩ := Finset.mem_Icc.mp hm
    by_cases h : n ≤ m
    · have he := forward_offset A α h
      rw [he] at hp ⊢
      have hpos : 0 < m - n := by
        by_contra! hh
        rw [show m - n = 0 by omega, rho_zero] at hp
        exact (lt_irrefl _ hp)
      exact ⟨m - n, mem_positiveOffsets.mpr
        ⟨hpos, (show m - n ≤ N - n by omega).trans (le_max_right _ _), hp⟩, rfl⟩
    · have he := backward_offset A α (le_of_not_ge h)
      rw [he] at hp ⊢
      exact ⟨n - m, mem_positiveOffsets.mpr
        ⟨by omega, (show n - m ≤ n - 1 by omega).trans (le_max_left _ _), hp⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hq₁, hqK, hqp⟩ := mem_positiveOffsets.mp hq
    by_cases h : q ≤ N - n
    · have he := forward_offset A α (show n ≤ n + q by omega)
      rw [show n + q - n = q by omega] at he
      exact ⟨n + q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, he.symm, hqp⟩
    · have hleft : q ≤ n - 1 := by omega
      have he := backward_offset A α (show n - q ≤ n by omega)
      rw [show n - (n - q) = q by omega] at he
      exact ⟨n - q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, he.symm, hqp⟩

private lemma distance_bound (A : Mat) (hA : IsUnit A.det) (α : V) (N : ℕ) :
    (distances A α N).encard ≤ 9 := by
  classical
  let L := N / 2
  let records := (Finset.Icc 1 (N - 1)).filter fun q => L < q ∧ Record A α q
  let values := insert (prefixValue A α L) (records.image (rho A α))
  have hcard : records.card ≤ 8 := by
    apply card_records hA α L
    intro q hq
    obtain ⟨hqI, hqL, hqr⟩ := Finset.mem_filter.mp hq
    have hqN := (Finset.mem_Icc.mp hqI).2
    exact ⟨hqL, by dsimp [L]; omega, hqr⟩
  have hsubset : distances A α N ⊆ (values : Set ℝ) := by
    rintro r ⟨n, hn, ⟨m, hm, hpos⟩, hr⟩
    let K := max (n - 1) (N - n)
    have hne : (positiveOffsets A α K).Nonempty := by
      have hmem : torusDist A (((m : ℝ) - n) • α) ∈
          {r : ℝ | ∃ m ∈ Finset.Icc 1 N, r = torusDist A (((m : ℝ) - n) • α) ∧ 0 < r} :=
        ⟨m, hm, rfl, hpos⟩
      rw [offsets_set A α hn] at hmem
      obtain ⟨q, hq, -⟩ := hmem
      exact ⟨q, hq⟩
    obtain ⟨q, hq, hqval, hqr⟩ := prefix_record hA hne
    obtain ⟨hn₁, hnN⟩ := Finset.mem_Icc.mp hn
    obtain ⟨hq₁, hqK, hqp⟩ := mem_positiveOffsets.mp hq
    have hLK : L ≤ K := by
      dsimp [L, K]
      omega
    have hKN : K ≤ N - 1 := by
      dsimp [K]
      omega
    rw [hr, nearestDist, offsets_set A α hn]
    change prefixValue A α K ∈ values
    rw [← hqval]
    by_cases hqL : q ≤ L
    · have hq' : q ∈ positiveOffsets A α L := mem_positiveOffsets.mpr ⟨hq₁, hqL, hqp⟩
      obtain ⟨p, hp, hpval⟩ := prefix_attain ⟨q, hq'⟩
      obtain ⟨hp₁, hpL, hpp⟩ := mem_positiveOffsets.mp hp
      have hp' : p ∈ positiveOffsets A α K := mem_positiveOffsets.mpr ⟨hp₁, hpL.trans hLK, hpp⟩
      have heq : rho A α q = prefixValue A α L := le_antisymm
        (hqval.trans_le ((prefixValue_le hp').trans_eq hpval)) (prefixValue_le hq')
      rw [heq]
      exact Finset.mem_insert_self _ _
    · have hq' : q ∈ records :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hqK.trans hKN⟩, lt_of_not_ge hqL, hqr⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hq', rfl⟩)
  refine (Set.encard_le_encard hsubset).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  have h : values.card ≤ 9 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans hcard) 1)
  exact_mod_cast h

end Proof_S_arxiv_2009_08444

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_08444.main := by
  intro A hA α N
  apply Proof_S_arxiv_2009_08444.distance_bound A _ α N
  apply isUnit_iff_ne_zero.mpr
  intro h
  rw [h, abs_zero] at hA
  exact zero_ne_one hA
