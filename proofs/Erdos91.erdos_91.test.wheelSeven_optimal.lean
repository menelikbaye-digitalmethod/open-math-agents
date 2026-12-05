import FormalConjectures.ErdosProblems.«91»
/-! # A polynomial bound for planar two-distance sets -/
-- Credit: @steveDOTdigital
open Finset EuclideanGeometry
namespace OMA.Wheel
private theorem qb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ i j, i ≠ j → let d := (x i - x j)^2 + (y i - y j)^2; d = a ∨ d = b) :
    Fintype.card ι ≤ 6 := by
  classical
  let v (i : ι) : Fin 6 → ℝ := ![1, x i, y i, x i ^ 2, x i * y i, y i ^ 2]
  by_contra! hcard
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 fun hl : LinearIndependent ℝ v => by
    have := hl.fintype_card_le_finrank
    simp at this
    omega
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, c i • LinearMap.proj i
  let T := L.comp (L.compLeft ι)
  let P (f g : ι → ℝ) (i j : ι) := f i * g j
  have hL (k : Fin 6) : L (fun i => v i k) = 0 := by
    simpa [L, Finset.sum_apply] using congrFun hc k
  have hP (f g : ι → ℝ) : T (P f g) = L f * L g := by
    change L (fun i => L (f i • g)) = _
    simp_rw [map_smul, smul_eq_mul]
    simpa only [Pi.smul_def, smul_eq_mul, mul_comm] using L.map_smul (L g) f
  let K (i j : ι) := (((x i-x j)^2+(y i-y j)^2)-a)*(((x i-x j)^2+(y i-y j)^2)-b)
  let q : ι → ℝ := (fun i => x i ^ 2) + (fun i => y i ^ 2)
  let one : ι → ℝ := fun _ => 1
  simp [v, Fin.forall_fin_succ] at hL
  have he : K = P (fun i => q i^2 - (a+b)*q i + a*b) one +
      P one (fun i => q i^2 - (a+b)*q i) +
      P (fun i => 2*q i) q +
      P (fun i => (a+b-4*q i)*x i) x +
      P x (fun i => (a+b-4*q i)*x i) +
      P (fun i => (a+b-4*q i)*y i) y +
      P y (fun i => (a+b-4*q i)*y i) +
      P (fun i => 4*x i^2) (fun i => x i^2) +
      P (fun i => 8*x i*y i) (fun i => x i*y i) +
      P (fun i => 4*y i^2) (fun i => y i^2) := by
    funext i j
    simp only [K, P, q, one, Pi.add_apply]
    ring
  have hzero : T K = 0 := by
    rw [he]
    simp only [map_add, hP, q, one, hL,
      zero_mul, mul_zero, add_zero]
  have hd (i j : ι) : K i j = if i = j then a*b else 0 := by
    split_ifs with hij
    · subst j; simp [K]
    · rcases h i j hij with hh | hh <;> simp [K, hh]
  have hpos : 0 < T K := by
    have eqn : T K = ∑ i, c i ^ 2 * (a*b) := by
      simp [T, L, hd, mul_ite, sq, mul_assoc]
    rw [eqn]
    exact Finset.sum_pos' (fun i _ => by positivity) ⟨i₀, mem_univ _, by positivity⟩
  linarith
private theorem cover {s : Finset ℝ} (hc : s.card ≤ 2) (hp : ∀ t ∈ s, 0 < t) :
    ∃ r > 0, ∃ u > 0, ∀ t ∈ s, t = r ∨ t = u := by
  rcases Nat.eq_zero_or_pos s.card with hz | hz
  · exact ⟨1, one_pos, 1, one_pos, by simp [Finset.card_eq_zero.mp hz]⟩
  by_cases ho : s.card = 1
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp ho
    exact ⟨r, hp r (by simp), r, hp r (by simp), by simp⟩
  obtain ⟨r,u,_,rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
  exact ⟨r,hp r (by simp),u,hp u (by simp),by simp⟩

private theorem sl (A : Finset ℝ²) (hc : A.card = 7) : 3 ≤ distinctDistances A := by
  classical
  by_contra! hsmall
  have hp (t : ℝ) (ht : t ∈ distanceSet A) : 0 < t := by
    obtain ⟨⟨p,q⟩,h,rfl⟩ := Finset.mem_image.mp ht
    exact dist_pos.mpr (Finset.mem_offDiag.mp h).2.2
  obtain ⟨r,hr,u,hu,h⟩ := cover (s := distanceSet A) (by change distinctDistances A ≤ 2; omega) hp
  simpa [hc] using qb (ι := A) (fun p => p.val 0) (fun p => p.val 1)
    (r^2) (u^2) (sq_pos_of_pos hr) (sq_pos_of_pos hu) (by
      intro i j hij
      have hd : dist i.val j.val ∈ distanceSet A := Finset.mem_image.mpr
        ⟨(i.val,j.val), Finset.mem_offDiag.mpr ⟨i.property,j.property,fun e => hij (Subtype.ext e)⟩,rfl⟩
      have hsq : dist i.val j.val ^ 2 = (i.val 0-j.val 0)^2+(i.val 1-j.val 1)^2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp [Real.dist_eq, sq_abs]
      rcases h _ hd with e | e <;> rw [e] at hsq
      · exact Or.inl hsq.symm
      · exact Or.inr hsq.symm)

private def xy : Fin 7 → ℤ × ℤ
  | 0 => (2,1) | 1 => (4,1) | 2 => (3,2) | 3 => (1,2) | 4 => (0,1) | 5 => (1,0) | 6 => (3,0)
private noncomputable def pt (i : Fin 7) : ℝ² :=
  !₂[(xy i).1 / (2 : ℝ), ((xy i).2 : ℝ) * Real.sqrt 3 / 2]
private def sq4 (i j : Fin 7) : ℤ :=
  ((xy i).1 - (xy j).1)^2 + 3 * ((xy i).2 - (xy j).2)^2
private theorem we : Erdos91.wheelSeven = Finset.univ.image pt := by
  have hu : (Finset.univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} := by decide
  rw [hu]
  simp only [Finset.image_insert, Finset.image_singleton]
  norm_num [Erdos91.wheelSeven, pt, xy, mul_comm (2 : ℝ)]
private theorem pi : Function.Injective pt := fun i j e =>
  (by decide : ∀ i j : Fin 7, xy i = xy j → i = j) i j
    (Prod.ext (by simpa [pt] using congrArg (· 0) e) (by simpa [pt] using congrArg (· 1) e))
private theorem sqd (i j : Fin 7) :
    4 * dist (pt i) (pt j)^2 = ((sq4 i j : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [pt, Real.dist_eq, sq_abs, sq4]
  ring_nf
  norm_num
  ring
private theorem upper : distinctDistances Erdos91.wheelSeven ≤ 3 := by
  classical
  have hcases : ∀ i j : Fin 7, i ≠ j → sq4 i j = 4 ∨ sq4 i j = 12 ∨ sq4 i j = 16 := by decide
  have hsub : distanceSet Erdos91.wheelSeven ⊆ {1,Real.sqrt 3,2} := by
    intro t ht
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hp,hq,hne⟩ := Finset.mem_offDiag.mp hpq
    rw [we] at hp hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    have hs := sqd i j
    have h₀ := dist_nonneg (x := pt i) (y := pt j)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases i j (fun h => hne (congrArg pt h)) with h | h | h <;> rw [h] at hs <;> norm_num at hs
    · left; rcases hs with h | h <;> linarith
    · right; left; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3,
        sq_nonneg (dist (pt i) (pt j) - Real.sqrt 3)]
    · right; right; nlinarith
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

theorem optimal : Erdos91.IsOptimal Erdos91.wheelSeven 7 := by
  classical
  have hc : Erdos91.wheelSeven.card = 7 := by
    rw [we, Finset.card_image_of_injective _ pi]; simp
  refine ⟨hc, le_antisymm ?_ (Nat.sInf_le ⟨_,hc,rfl⟩)⟩
  refine upper.trans (le_csInf ⟨_, Erdos91.wheelSeven, hc, rfl⟩ ?_)
  rintro _ ⟨A, hA, rfl⟩
  exact sl A hA

end OMA.Wheel

theorem OMA.solution : type_of% @Erdos91.erdos_91.test.wheelSeven_optimal := OMA.Wheel.optimal
