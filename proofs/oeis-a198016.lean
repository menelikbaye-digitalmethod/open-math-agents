import OMAStatements.S_oeis_a198016

namespace OMA.Proof_oeis_a198016

open S_oeis_a198016
open scoped BigOperators

@[simp] private lemma mem_orbit {k : ℕ} {r : Equiv.Perm (Fin k)} {d e : Fin k} :
    e ∈ orbit r d ↔ r.SameCycle d e := by
  simp [orbit]

private lemma orbit_eq_iff {k : ℕ} {r : Equiv.Perm (Fin k)} {d e : Fin k} :
    orbit r d = orbit r e ↔ r.SameCycle d e := by
  constructor
  · intro h
    have he : e ∈ orbit r e := mem_orbit.mpr (Equiv.Perm.SameCycle.refl r e)
    exact mem_orbit.mp (h ▸ he)
  · intro h
    ext x
    simp only [mem_orbit]
    exact ⟨h.symm.trans, h.trans⟩

private lemma orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit r d ∈ orbits r :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- The orbits of a permutation partition the darts. -/
private lemma sum_card_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
    ∑ S ∈ orbits r, S.card = k := by
  classical
  calc
    ∑ S ∈ orbits r, S.card = ∑ S ∈ orbits r,
        (Finset.univ.filter (fun d => orbit r d = S)).card := by
      apply Finset.sum_congr rfl
      intro S hS
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hS
      congr 1
      ext e
      simp only [mem_orbit, Finset.mem_filter, Finset.mem_univ, true_and, orbit_eq_iff]
      exact ⟨Equiv.Perm.SameCycle.symm, Equiv.Perm.SameCycle.symm⟩
    _ = (Finset.univ : Finset (Fin k)).card :=
      (Finset.card_eq_sum_card_image (orbit r) Finset.univ).symm
    _ = k := by simp

private lemma isCycleOn_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    r.IsCycleOn (orbit r d : Set (Fin k)) := by
  refine ⟨r.bijOn (fun e => ?_), fun e he f hf => ?_⟩
  · simp
  · exact (mem_orbit.mp he).symm.trans (mem_orbit.mp hf)

private lemma count_boundaryWord (M : MapData) (d : Fin M.size) (hd : d ∈ outside M) :
    (boundaryWord M d).count 2 = ((outside M).filter (fun e => degree M e = 2)).card := by
  classical
  let r := face M
  let f : ℕ → Fin M.size := fun j => (r ^ j) d
  have hcycle : r.IsCycleOn (outside M : Set (Fin M.size)) := isCycleOn_orbit r M.root
  have hmap (j : ℕ) : f j ∈ outside M := mem_orbit.mpr (mem_orbit.mp hd).pow_right
  have hcount : (boundaryWord M d).count 2 =
      ((Finset.range (outside M).card).filter (fun j => degree M (f j) = 2)).card := by
    rw [boundaryWord, List.count, List.countP_map]
    have hnodup : (List.range (outside M).card).Nodup := List.nodup_range
    simpa [f, r, List.toFinset_range, Function.comp_def, beq_eq_decide] using
      (hnodup.card_eq_countP (P := fun j => degree M (f j) = 2)).symm
  rw [hcount]
  refine Finset.card_nbij f ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨hmap j, (Finset.mem_filter.mp hj).2⟩
  · intro i hi j hj hij
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hmod := (hcycle.pow_apply_eq_pow_apply hd).mp hij
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hmod
  · intro e he
    obtain ⟨he, he₂⟩ := Finset.mem_filter.mp he
    obtain ⟨j, hj, hje⟩ := hcycle.exists_pow_eq hd he
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by simpa [f, hje]⟩, hje⟩

/-- Each vertex of degree two is met by the exterior face at exactly one dart. -/
private lemma count_degreeTwo (M : MapData)
    (hsimple : ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e)
    (hboundary : ∀ d, degree M d = 2 → ∃ e ∈ outside M, M.turn.SameCycle d e) :
    ((outside M).filter (fun d => degree M d = 2)).card =
      ((orbits M.turn).filter (fun V => V.card = 2)).card := by
  refine Finset.card_nbij (orbit M.turn) ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_filter.mpr ⟨orbit_mem_orbits _ _, (Finset.mem_filter.mp hd).2⟩
  · intro d hd e he hde
    have hd' := mem_orbit.mp (Finset.mem_filter.mp hd).1
    have he' := mem_orbit.mp (Finset.mem_filter.mp he).1
    exact hsimple d e (hd'.symm.trans he') (orbit_eq_iff.mp hde)
  · intro V hV
    obtain ⟨hV, hV₂⟩ := Finset.mem_filter.mp hV
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨e, he, hde⟩ := hboundary d hV₂
    have h : orbit M.turn d = orbit M.turn e := orbit_eq_iff.mpr hde
    have he₂ : degree M e = 2 := by rw [degree, ← h, hV₂]
    exact ⟨e, Finset.mem_filter.mpr ⟨he, he₂⟩, h.symm⟩

private lemma sum_card_add_filter {k : ℕ} (S : Finset (Finset (Fin k))) (a : ℕ)
    (h : ∀ F ∈ S, F.card = a ∨ F.card = a + 1) :
    (∑ F ∈ S, F.card) + (S.filter (fun F => F.card = a)).card = (a + 1) * S.card := by
  calc
    _ = ∑ F ∈ S, (F.card + if F.card = a then 1 else 0) := by
      simp [Finset.sum_add_distrib]
    _ = ∑ _F ∈ S, (a + 1) := by
      apply Finset.sum_congr rfl
      intro F hF
      obtain hF | hF := h F hF
      · simp [hF]
      · simp [hF]
    _ = _ := by simp [Nat.mul_comm]

/-- Counting darts at vertices and faces and using Euler's formula gives the boundary excess. -/
private lemma patch_boundary_count (word : List ℕ) (M : MapData) (h : IsPatch word M) :
    2 * word.count 2 = word.length + 2 := by
  obtain ⟨hflip, _, _, _, _, _, heuler, hsimple, hdegree, hfaces, hpent, _, d, hd, hword⟩ := h
  have hdegreeBoundary (e : Fin M.size) (he : degree M e = 2) :
      ∃ f ∈ outside M, M.turn.SameCycle e f := by
    rcases hdegree e with h₃ | ⟨_, hf⟩
    · omega
    · exact hf
  have hcount := (count_boundaryWord M d hd).trans (count_degreeTwo M hsimple hdegreeBoundary)
  have hcountWord : word.count 2 = ((orbits M.turn).filter (fun V => V.card = 2)).card := by
    rcases hword with hword | hword <;> simpa [hword] using hcount
  have hlength : word.length = (outside M).card := by
    have hlength' : (boundaryWord M d).length = (outside M).card := by simp [boundaryWord]
    rcases hword with hword | hword <;> simpa [hword] using hlength'
  have hvertexSizes (V : Finset (Fin M.size)) (hV : V ∈ orbits M.turn) :
      V.card = 2 ∨ V.card = 2 + 1 := by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hV
    rcases hdegree e with he | ⟨he, _⟩
    · exact Or.inr he
    · exact Or.inl he
  have hvertices := sum_card_add_filter (orbits M.turn) 2 hvertexSizes
  rw [sum_card_orbits, ← hcountWord] at hvertices
  have hinside := sum_card_add_filter (inside M) 5 hfaces
  rw [hpent] at hinside
  have houtside : outside M ∈ orbits (face M) := orbit_mem_orbits _ _
  have hfaceDarts : (∑ F ∈ inside M, F.card) + (outside M).card = M.size := by
    rw [inside, Finset.sum_erase_add _ _ houtside, sum_card_orbits]
  have hfaceCount : (inside M).card + 1 = (orbits (face M)).card :=
    Finset.card_erase_add_one houtside
  have hflipPow : M.flip ^ 2 = 1 := by
    apply Equiv.ext
    intro e
    simpa [pow_two, Equiv.Perm.mul_apply] using (hflip e).1
  have hsupp : M.flip.support = Finset.univ := by
    ext e
    simp [(hflip e).2]
  have heven := Equiv.Perm.two_dvd_card_support hflipPow
  rw [hsupp, Finset.card_univ, Fintype.card_fin] at heven
  obtain ⟨edges, hedges⟩ := heven
  omega

private lemma side_counts (s : ℕ) : (side s).length = 2 * s + 1 ∧ (side s).count 2 = s + 1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rcases ih with ⟨hlen, hcount⟩
    simp [side, List.replicate_succ] at hlen hcount ⊢
    omega

private lemma boundary_excess (n : ℕ) :
    2 * (boundary n).count 2 = (boundary n).length + 4 := by
  simp only [boundary, List.length_append, List.count_append, (side_counts _).1, (side_counts _).2]
  omega

private lemma no_patch (n : ℕ) (M : MapData) : ¬ IsPatch (boundary n) M := by
  intro h
  have := patch_boundary_count _ M h
  have := boundary_excess n
  omega

private lemma series_eq_zero : series = 0 := by
  ext n
  let : IsEmpty (Classes (boundary n)) :=
    ⟨fun q => Quot.inductionOn q fun P => no_patch n P.val P.property⟩
  simp [series]

end OMA.Proof_oeis_a198016

open OMA.Proof_oeis_a198016 in
/-- The prescribed boundary has four more degree-two than degree-three vertices.
Euler's formula gives a difference of two for a patch with four pentagons. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a198016.main) := by
  intro hmain
  have h := congrArg (PowerSeries.coeff (R := ℚ) (0 + 2)) hmain.2
  rw [series_eq_zero, zero_mul, map_zero, PowerSeries.coeff_mul_X_pow,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  norm_num [map_sub, map_add, map_mul, map_pow, map_ofNat] at h
