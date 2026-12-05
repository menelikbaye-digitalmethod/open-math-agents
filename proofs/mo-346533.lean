import OMAStatements.S_mo_346533
import Mathlib

open Set Metric OMA.S_mo_346533

theorem OMA.rot0 (p z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    rotateAbout p θ z 0 = p 0 + Real.cos θ * (z 0 - p 0) - Real.sin θ * (z 1 - p 1) := by
  simp [rotateAbout]

theorem OMA.rot1 (p z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    rotateAbout p θ z 1 = p 1 + Real.sin θ * (z 0 - p 0) + Real.cos θ * (z 1 - p 1) := by
  simp [rotateAbout]

theorem OMA.ext2 {z w : EuclideanSpace ℝ (Fin 2)} (h0 : z 0 = w 0) (h1 : z 1 = w 1) :
    z = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem OMA.rot_dist (p z w : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    dist (rotateAbout p θ z) (rotateAbout p θ w) = dist z w := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two, OMA.rot0, OMA.rot1, Real.dist_eq, sq_abs]
  linear_combination ((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2) * Real.sin_sq_add_cos_sq θ

theorem OMA.rot_rot (p z : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    rotateAbout p θ (rotateAbout p φ z) = rotateAbout p (θ + φ) z := by
  apply OMA.ext2
  · simp only [OMA.rot0, OMA.rot1, Real.cos_add, Real.sin_add]; ring
  · simp only [OMA.rot0, OMA.rot1, Real.cos_add, Real.sin_add]; ring

theorem OMA.rot_zero (p z : EuclideanSpace ℝ (Fin 2)) : rotateAbout p 0 z = z := by
  apply OMA.ext2
  · simp only [OMA.rot0, Real.cos_zero, Real.sin_zero]; ring
  · simp only [OMA.rot1, Real.cos_zero, Real.sin_zero]; ring

theorem OMA.rot_p (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : rotateAbout p θ p = p := by
  apply OMA.ext2
  · simp only [OMA.rot0]; ring
  · simp only [OMA.rot1]; ring

theorem OMA.rot_inv (p z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    rotateAbout p θ (rotateAbout p (-θ) z) = z := by
  rw [OMA.rot_rot, add_neg_cancel, OMA.rot_zero]

theorem OMA.rot_inv' (p z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    rotateAbout p (-θ) (rotateAbout p θ z) = z := by
  rw [OMA.rot_rot, neg_add_cancel, OMA.rot_zero]

theorem OMA.rot_cont (p : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => rotateAbout p q.1 q.2) := by
  unfold rotateAbout
  fun_prop

theorem OMA.rot_cont1 (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Continuous (rotateAbout p θ) := by
  unfold rotateAbout
  fun_prop

theorem OMA.rot_open (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) : IsOpen (rotateAbout p θ '' U) := by
  have : rotateAbout p θ '' U = rotateAbout p (-θ) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      show rotateAbout p (-θ) (rotateAbout p θ u) ∈ U
      rw [OMA.rot_inv']
      exact hu
    · intro hz
      exact ⟨_, hz, OMA.rot_inv p z θ⟩
  rw [this]
  exact hU.preimage (OMA.rot_cont1 p (-θ))

theorem OMA.rot_periodic (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ∃ θ' ∈ Icc 0 (2 * Real.pi), rotateAbout p θ' = rotateAbout p θ := by
  refine ⟨toIcoMod Real.two_pi_pos 0 θ, ?_, ?_⟩
  · have := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
    rw [zero_add] at this
    exact Ico_subset_Icc_self this
  · have h : toIcoMod Real.two_pi_pos 0 θ =
        θ - (toIcoDiv Real.two_pi_pos 0 θ : ℝ) * (2 * Real.pi) := by
      unfold toIcoMod
      rw [zsmul_eq_mul]
    funext z
    rw [h]
    simp only [rotateAbout, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

theorem OMA.rank2 : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
  norm_num

theorem OMA.rot_cont2 (p x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun θ : ℝ => rotateAbout p (-θ) x) := by
  unfold rotateAbout
  fun_prop

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346533.main) := by
  rintro ⟨K, p, hK, ⟨u, hu, v, hv, huv, hduv⟩, P⟩
  obtain ⟨x, hxK, hxmax⟩ := hK.exists_isMaxOn ⟨u, hu⟩
    ((continuous_id.dist continuous_const).continuousOn :
      ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) => dist z p) K)
  have hmax : ∀ z ∈ K, dist z p ≤ dist x p := fun z hz => isMaxOn_iff.mp hxmax z hz
  have hDle : ∀ z ∈ K, ∀ w ∈ K, dist z w ≤ Metric.diam K :=
    fun z hz w hw => Metric.dist_le_diam_of_mem hK.isBounded hz hw
  have hDpos : 0 < Metric.diam K := lt_trans (dist_pos.mpr huv) hduv
  have hspos : 0 < dist x p := by
    by_contra h
    push Not at h
    have hu0 : dist u p = 0 := le_antisymm ((hmax u hu).trans h) dist_nonneg
    have hv0 : dist v p = 0 := le_antisymm ((hmax v hv).trans h) dist_nonneg
    exact huv ((dist_eq_zero.mp hu0).trans (dist_eq_zero.mp hv0).symm)
  have hrotle : ∀ θ : ℝ, ∀ z ∈ rotateAbout p θ '' K, dist z p ≤ dist x p := by
    rintro θ _ ⟨k, hk, rfl⟩
    calc dist (rotateAbout p θ k) p = dist (rotateAbout p θ k) (rotateAbout p θ p) := by
          rw [OMA.rot_p]
      _ = dist k p := OMA.rot_dist _ _ _ _
      _ ≤ dist x p := hmax k hk
  have hint : ∀ θ : ℝ, ∀ z ∈ interior (rotateAbout p θ '' K), dist z p < dist x p := by
    intro θ z hz
    have h1 : rotateAbout p θ '' K ⊆ closedBall p (dist x p) :=
      fun w hw => mem_closedBall.mpr (hrotle θ w hw)
    have h2 := interior_mono h1 hz
    rw [interior_closedBall p hspos.ne'] at h2
    exact mem_ball.mp h2
  let Θ : Set ℝ := Icc 0 (2 * Real.pi) ∩ (fun θ => rotateAbout p (-θ) x) ⁻¹' K
  let W : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => rotateAbout p q.1 q.2) '' (Θ ×ˢ K)
  have hΘc : IsCompact Θ := by
    apply isCompact_Icc.inter_right
    exact hK.isClosed.preimage (OMA.rot_cont2 p x)
  have hWc : IsCompact W := (hΘc.prod hK).image (OMA.rot_cont p)
  have hWcl : IsClosed W := hWc.isClosed
  have hsubW : ∀ ψ : ℝ, x ∈ rotateAbout p ψ '' K → rotateAbout p ψ '' K ⊆ W := by
    intro ψ hxψ
    obtain ⟨θ', hθ'I, hθ'eq⟩ := OMA.rot_periodic p ψ
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨(θ', k), ⟨⟨hθ'I, ?_⟩, hk⟩, ?_⟩
    · obtain ⟨k', hk', hk'eq⟩ := hxψ
      show rotateAbout p (-θ') x ∈ K
      rw [← hk'eq, ← hθ'eq, OMA.rot_inv']
      exact hk'
    · show rotateAbout p θ' k = rotateAbout p ψ k
      rw [hθ'eq]
  have hKW : K ⊆ W := by
    intro k hk
    have h0 : rotateAbout p 0 k = k := OMA.rot_zero p k
    have hx0 : x ∈ rotateAbout p 0 '' K := ⟨x, hxK, OMA.rot_zero p x⟩
    exact hsubW 0 hx0 ⟨k, hk, h0⟩
  have hWle : ∀ w ∈ W, dist w p ≤ dist x p := by
    rintro _ ⟨⟨θ, k⟩, ⟨_, hk⟩, rfl⟩
    exact hrotle θ _ ⟨k, hk, rfl⟩
  have key : ∀ y ∈ W, y ≠ x → dist x y < Metric.diam K → y ∈ interior W := by
    intro y hyW hyx hxy
    by_contra hyint
    obtain ⟨⟨θ₀, y'⟩, ⟨⟨_, hθ₀x⟩, hy'K⟩, hyeq⟩ := hyW
    simp only at hyeq
    have hθ₀x' : rotateAbout p (-θ₀) x ∈ K := hθ₀x
    have hxx' : rotateAbout p θ₀ (rotateAbout p (-θ₀) x) = x := OMA.rot_inv p x θ₀
    have hne : rotateAbout p (-θ₀) x ≠ y' := by
      intro h
      apply hyx
      rw [← hyeq, ← h, hxx']
    have hd : dist (rotateAbout p (-θ₀) x) y' < Metric.diam K := by
      rw [← OMA.rot_dist p _ y' θ₀, hxx', hyeq]
      exact hxy
    obtain ⟨φ, hx'φ, _, hor⟩ := P _ hθ₀x' y' hy'K hne hd
    have hxψ : x ∈ rotateAbout p (θ₀ + φ) '' K := by
      obtain ⟨k, hk, hkeq⟩ := hx'φ
      refine ⟨k, hk, ?_⟩
      rw [← OMA.rot_rot, hkeq, hxx']
    have hsub := hsubW _ hxψ
    rcases hor with h | h
    · have h1 := hint φ _ h
      have h2 : dist (rotateAbout p (-θ₀) x) p = dist x p := by
        calc dist (rotateAbout p (-θ₀) x) p
            = dist (rotateAbout p (-θ₀) x) (rotateAbout p (-θ₀) p) := by rw [OMA.rot_p]
          _ = dist x p := OMA.rot_dist _ _ _ _
      linarith
    · apply hyint
      rw [← hyeq]
      refine interior_maximal ?_ (OMA.rot_open p θ₀ isOpen_interior) ⟨y', h, rfl⟩
      rintro _ ⟨z, hz, rfl⟩
      apply hsub
      obtain ⟨k, hk, rfl⟩ := interior_subset hz
      exact ⟨k, hk, (OMA.rot_rot p k θ₀ φ).symm⟩
  by_cases hw : ∃ w ∈ K, w ≠ x ∧ dist w x < Metric.diam K
  · obtain ⟨w, hwK, hwx, hwD⟩ := hw
    have hr : 0 < dist w x := dist_pos.mpr hwx
    have hS := (isConnected_sphere OMA.rank2 x hr.le).isPreconnected
    set r := dist w x with hrdef
    set s := dist x p with hsdef
    let far : EuclideanSpace ℝ (Fin 2) := x + (r / s) • (x - p)
    have hfar1 : dist far x = r := by
      show dist (x + (r / s) • (x - p)) x = r
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, ← hsdef,
        Real.norm_eq_abs, abs_of_pos (div_pos hr hspos)]
      field_simp
    have hfar2 : dist far p = s + r := by
      show dist (x + (r / s) • (x - p)) p = s + r
      have : x + (r / s) • (x - p) - p = (1 + r / s) • (x - p) := by
        rw [add_smul, one_smul]; abel
      rw [dist_eq_norm, this, norm_smul, ← dist_eq_norm, ← hsdef, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      field_simp
    have hfarW : far ∉ W := by
      intro hf
      have := hWle far hf
      linarith
    obtain ⟨z, hzS, hz1, hz2⟩ := hS (interior W) Wᶜ isOpen_interior hWcl.isOpen_compl
      (by
        intro z hz
        by_cases hzW : z ∈ W
        · left
          have hzr : dist z x = r := mem_sphere.mp hz
          apply key z hzW
          · intro h
            rw [h, dist_self] at hzr
            linarith
          · rw [dist_comm, hzr]
            exact hwD
        · right
          exact hzW)
      ⟨w, mem_sphere.mpr rfl, key w (hKW hwK) hwx (by rw [dist_comm]; exact hwD)⟩
      ⟨far, mem_sphere.mpr hfar1, hfarW⟩
    exact hz2 (interior_subset hz1)
  · push Not at hw
    have hsph : ∀ k ∈ K, k ≠ x → dist k x = Metric.diam K :=
      fun k hk hkx => le_antisymm (hDle k hk x hxK) (hw k hk hkx)
    obtain ⟨θ, _, _, hor⟩ := P u hu v hv huv hduv
    have hq : (interior (rotateAbout p θ '' K)).Nonempty := by
      rcases hor with h | h
      · exact ⟨u, h⟩
      · exact ⟨v, h⟩
    have hsub : rotateAbout p θ '' K ⊆
        sphere (rotateAbout p θ x) (Metric.diam K) ∪ {rotateAbout p θ x} := by
      rintro _ ⟨k, hk, rfl⟩
      by_cases hkx : k = x
      · right
        rw [hkx]
        rfl
      · left
        rw [mem_sphere, OMA.rot_dist]
        exact hsph k hk hkx
    have hempty := interior_mono hsub
    rw [interior_union_isClosed_of_interior_empty isClosed_sphere (interior_singleton _),
      interior_sphere _ hDpos.ne'] at hempty
    obtain ⟨q, hq⟩ := hq
    exact hempty hq
