import OMAStatements.S_mo_186186
import Mathlib
open OMA.S_mo_186186 TopologicalSpace
 theorem OMA.solution : type_of% @OMA.S_mo_186186.main := by
  intro X inst G Z p nat F fr fl I U cover prod z
  dsimp only
  constructor
  · rintro ⟨g, rfl⟩
    choose f hf k hk he using fun i => prod i (G.res le_top g)
    refine ⟨f, fun i => ⟨hf i, ?_⟩⟩
    rw [nat, he i, map_mul, show p _ (k i) = 1 from hk i, mul_one]
  · intro f hf small
    have aux {H : Type} [Group H] (a b c d : H) : b⁻¹ * a = d * c⁻¹ ↔ a*c = b*d := by
      constructor <;> intro h
      · calc
          a*c = b*(b⁻¹*a)*c := by group
          _ = b*d := by rw [h]; group
      · calc
          b⁻¹*a = b⁻¹*(a*c)*c⁻¹ := by group
          _ = d*c⁻¹ := by rw [h]; group
    constructor
    · rintro ⟨g, hg, rfl⟩
      let a := fun i => G.res (le_top : U i ≤ ⊤) g
      refine ⟨fun i => (f i)⁻¹ * a i, ?_, ?_⟩
      · intro i
        constructor
        · change p _ ((f i)⁻¹ * a i) = 1
          simp [a, (hf i).2, nat]
        · intro hs
          exact (F _).mul_mem ((F _).inv_mem (hf i).1) (fr le_top (hg hs))
      · intro i j
        apply (aux _ _ _ _).2
        rw [← G.res_mul, ← G.res_mul]
        simp [a, G.comp]
    · rintro ⟨k, hk, hc⟩
      have compat (i j : I) : G.res (inf_le_left : U i ⊓ U j ≤ U i) (f i*k i) = G.res inf_le_right (f j*k j) := by
        simp only [G.res_mul]
        exact (aux _ _ _ _).1 (hc i j)
      obtain ⟨b, hb, _⟩ := G.glue U (fun _ => le_top) cover _ compat
      refine ⟨b, ?_, ?_⟩
      · intro hs
        apply fl U (fun _ => le_top) cover b
        intro i
        rw [hb]
        exact (F _).mul_mem (hf i).1 ((hk i).2 hs)
      · have hb' : ∀ i, Z.res (le_top : U i ≤ ⊤) (p _ b) = Z.res le_top z := by
          intro i
          rw [nat, hb, map_mul, show p _ (k i) = 1 from (hk i).1, mul_one, (hf i).2]
        obtain ⟨w, hw, uniq⟩ := Z.glue U (fun _ => le_top) cover (fun i => Z.res (le_top : U i ≤ ⊤) z) (fun i j => by simp only [Z.comp])
        exact (uniq _ hb').trans (uniq _ (fun _ => rfl)).symm
