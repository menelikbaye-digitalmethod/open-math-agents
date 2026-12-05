import OMAStatements.S_mo_512056

open OMA.S_mo_512056

private def extend (K : Type*) [Field K] {a b : ℕ} :
    (Fin a → K) →ₗ[K] (Fin b → K) where
  toFun x j := if h : j.val < a then x ⟨j.val,h⟩ else 0
  map_add' x y := by ext j; by_cases h : j.val < a <;> simp [h]
  map_smul' c x := by ext j; by_cases h : j.val < a <;> simp [h]

private lemma extend_inj (K : Type*) [Field K] {a b : ℕ} (hab : a ≤ b) :
    Function.Injective (extend K (a := a) (b := b)) := by
  intro x y he
  funext i
  simpa [extend,i.isLt] using congrFun he (Fin.castLE hab i)

theorem OMA.solution : type_of% @OMA.S_mo_512056.main := by
  classical
  intro K I inst
  letI := inst
  have criterion (a b : I →₀ ℕ) : minor K I a b ↔ ∀ i, a i ≤ b i := by
    constructor
    · rintro ⟨c,⟨q,hq⟩,⟨e,he⟩⟩ i
      have h1 := (q i).finrank_le_finrank_of_surjective (hq i)
      have h2 := LinearMap.finrank_le_finrank_of_injective (he i)
      simpa using h1.trans h2
    · intro h
      exact ⟨a,⟨fun _ => LinearMap.id, fun _ => Function.surjective_id⟩,
        ⟨fun _ => extend K, fun i => extend_inj K (h i)⟩⟩
  refine ⟨criterion, ?_⟩
  constructor
  · intro hw
    by_contra hfin
    haveI : Infinite I := not_finite_iff_infinite.mp hfin
    let e := Infinite.natEmbedding I
    obtain ⟨u,v,huv,h⟩ := hw (fun j => Finsupp.single (e j) 1)
    have bounds := (criterion _ _).mp h (e u)
    have hne : e v ≠ e u := fun h => huv.ne (e.injective h).symm
    simpa [Finsupp.single_apply,hne] using bounds
  · intro hf
    haveI : Finite I := hf
    intro f
    obtain ⟨i,j,hij,h⟩ := wellQuasiOrdered_le (fun n t => f n t)
    exact ⟨i,j,hij,(criterion _ _).mpr h⟩
