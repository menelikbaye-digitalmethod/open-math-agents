import OMAStatements.S_mo_263268

open OMA.S_mo_263268

theorem OMA.solution : type_of% @OMA.S_mo_263268.main := by
  intro X I B C _ _ _ _ _ _ _ π _ _ central U _ _ c b hc hb lift diag rev coc
  have inside : ∀ i j k, Set.MapsTo (defect b i j k) (triple U i j k) π.ker := by
    intro i j k x h
    rcases h with ⟨⟨hi,hj⟩,hk⟩
    simpa [defect, MonoidHom.mem_ker, lift i j x ⟨hi,hj⟩,
      lift j k x ⟨hj,hk⟩, lift k i x ⟨hk,hi⟩] using coc i j k x ⟨⟨hi,hj⟩,hk⟩
  have comm (z : B) (hz : z ∈ π.ker) (y : B) : y * z = z * y :=
    (Subgroup.mem_center_iff.mp (central hz)) y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k
    refine ⟨inside i j k, ?_⟩
    exact ((hb i j).mono (by grind [triple, overlap])).mul
      ((hb j k).mono (by grind [triple, overlap])) |>.mul
      ((hb k i).mono (by grind [triple, overlap]))
  · intro i j k x hx
    rcases hx with ⟨⟨hi,hj⟩,hk⟩
    constructor
    · have h := comm _ (inside i j k ⟨⟨hi,hj⟩,hk⟩) (b i j x)
      calc
        defect b j k i x = (b i j x)⁻¹ * defect b i j k x * b i j x := by unfold defect; group
        _ = (b i j x)⁻¹ * (b i j x * defect b i j k x) := by rw [mul_assoc, ← h]
        _ = defect b i j k x := by group
    · simp only [defect, rev k i x ⟨hk,hi⟩, rev j k x ⟨hj,hk⟩,
        rev i j x ⟨hi,hj⟩, mul_inv_rev]
      group
  · intro i k x h
    rcases h with ⟨hi,hk⟩
    simp [defect, diag i x hi, rev i k x ⟨hi,hk⟩]
  · intro i j k l x hi hj hk hl
    have h := comm _ (inside j k l ⟨⟨hj,hk⟩,hl⟩) (b j l x * b l i x)
    have rotate (u v w : I) (hu : x ∈ U u) (hv : x ∈ U v) (hw : x ∈ U w) :
        defect b w u v x = defect b u v w x := by
      have h' := comm _ (inside u v w ⟨⟨hu,hv⟩,hw⟩) (b w u x)
      calc
        defect b w u v x = b w u x * defect b u v w x * (b w u x)⁻¹ := by unfold defect; group
        _ = defect b u v w x * b w u x * (b w u x)⁻¹ := by rw [h']
        _ = defect b u v w x := by group
    rw [rotate i j l hi hj hl, rotate j k l hj hk hl]
    calc
      _ = b i j x * (defect b j k l x * (b j l x * b l i x)) := by
        unfold defect
        rw [rev i k x ⟨hi,hk⟩, rev j l x ⟨hj,hl⟩]
        group
      _ = _ := by rw [← h]; unfold defect; group
