import OMAStatements.S_mo_295565

namespace PrincipalIntersection

theorem separate {R : Type*} [CommRing R] (M : Ideal R) [M.IsPrime]
    {u v : R} (hu : u ∈ M) (cancel : ∀ t : R, u ∣ t * v → u ∣ t) :
    ∃ P : Ideal R, P.IsPrime ∧ P ≤ M ∧ u ∈ P ∧ v ∉ P := by
  have cancelPow (n : ℕ) (t : R) : u ∣ t * v^n → u ∣ t := by
    induction n with
    | zero => simp
    | succ n ih => intro h; exact ih (cancel _ (by simpa [pow_succ,mul_assoc] using h))
  let S := M.primeCompl ⊔ Submonoid.powers v
  have disj : Disjoint (Ideal.span ({u} : Set R) : Set R) (S : Set R) := by
    apply Set.disjoint_left.mpr
    intro z hz hsUnion
    obtain ⟨s,hs,w,hw,rfl⟩ := Submonoid.mem_sup.mp hsUnion
    obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hw
    exact (Ideal.mem_primeCompl_iff.mp hs) (M.mem_of_dvd (cancelPow n s (Ideal.mem_span_singleton.mp hz)) hu)
  obtain ⟨P,hP,hinc,hdisj⟩ := Ideal.exists_le_prime_disjoint _ S disj
  refine ⟨P,hP,?_,(Ideal.span_singleton_le_iff_mem P).mp hinc,?_⟩
  · intro z hz
    by_contra h
    exact Set.disjoint_left.mp hdisj hz (Submonoid.mem_sup_left (Ideal.mem_primeCompl_iff.mpr h))
  · intro h
    exact Set.disjoint_left.mp hdisj h (Submonoid.mem_sup_right (Submonoid.mem_powers v))

theorem cancelFactor {R : Type*} [CommRing R] [IsDomain R] {a b c d u v : R}
    (hb : b ≠ 0) (hc : ∀ x, a ∣ x → b ∣ x → c ∣ x)
    (ha' : a = d*u) (hb' : b = d*v) (hc' : c = b*u) (t : R) (ht : u ∣ t*v) : u ∣ t := by
  have hat : a ∣ b*t := by
    rw [ha',hb',mul_assoc,mul_comm v t]
    exact mul_dvd_mul_left d ht
  have := hc (b*t) hat (dvd_mul_right _ _)
  rw [hc',mul_dvd_mul_iff_left hb] at this
  exact this

end PrincipalIntersection

open PrincipalIntersection

theorem OMA.solution : type_of% @OMA.S_mo_295565.main := by
  intro K _ R _ lift a ha inter b
  by_cases hb : b = 0
  · exact ⟨a, by simp [hb]⟩
  obtain ⟨c,hc⟩ := inter b
  have lcm (x : R) : c ∣ x ↔ a ∣ x ∧ b ∣ x := by
    simp only [← Ideal.mem_span_singleton, ← Ideal.mem_inf, hc]
  obtain ⟨v,hv⟩ := ((lcm c).mp dvd_rfl).1
  obtain ⟨u,hu⟩ := ((lcm c).mp dvd_rfl).2
  obtain ⟨d,hd⟩ := (lcm (a*b)).mpr ⟨dvd_mul_right _ _,dvd_mul_left _ _⟩
  have af : a = d*u := by
    apply mul_right_cancel₀ hb
    calc
      a*b = c*d := hd
      _ = d*u*b := by rw [hu]; ring
  have bf : b = d*v := by
    apply mul_left_cancel₀ ha
    calc
      a*b = c*d := hd
      _ = a*(d*v) := by rw [hv]; ring
  have cu := cancelFactor hb (fun x h k => (lcm x).mpr ⟨h,k⟩) af bf hu
  have cv := cancelFactor ha (fun x h k => (lcm x).mpr ⟨k,h⟩) bf af hv
  have cop : Ideal.span ({u} : Set R) ⊔ Ideal.span ({v} : Set R) = ⊤ := by
    by_contra hn
    obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal _ hn
    let _ : M.IsPrime := hM.isPrime
    obtain ⟨P,hP,pm,up,vp⟩ := separate M ((Ideal.span_singleton_le_iff_mem M).mp (le_sup_left.trans hle)) cu
    obtain ⟨Q,hQ,qm,vq,uq⟩ := separate M ((Ideal.span_singleton_le_iff_mem M).mp (le_sup_right.trans hle)) cv
    obtain ⟨V,inc,nonunits⟩ := M.image_subset_nonunits_valuationSubring hM.ne_top
    let f := Subring.inclusion inc
    let N := IsLocalRing.maximalIdeal V
    have lies : Ideal.comap f N = M := by
      apply Eq.symm
      apply hM.eq_of_le (Ideal.comap_ne_top f (IsLocalRing.maximalIdeal.isMaximal V).ne_top)
      intro x hx
      exact V.coe_mem_nonunits_iff.mp (nonunits ⟨x,hx,rfl⟩)
    obtain ⟨P',_,hp'⟩ := lift V.toSubring inc P M N hP hM.isPrime pm (IsLocalRing.maximalIdeal.isMaximal V).isPrime lies
    obtain ⟨Q',_,hq'⟩ := lift V.toSubring inc Q M N hQ hM.isPrime qm (IsLocalRing.maximalIdeal.isMaximal V).isPrime lies
    rcases (ValuationRing.le_total_ideal V).total P' Q' with h | h
    · have le : P ≤ Q := hp' ▸ hq' ▸ Ideal.comap_mono (f := f) h
      exact uq (le up)
    · have le : Q ≤ P := hq' ▸ hp' ▸ Ideal.comap_mono (f := f) h
      exact vp (le vq)
  refine ⟨d,?_⟩
  rw [af,bf,← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
    ← Ideal.mul_sup,cop,Ideal.mul_top]
