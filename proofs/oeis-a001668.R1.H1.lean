import OMAReductions.R_oeis_a001668_R1

open OMA.S_oeis_a001668

namespace HoneycombAtmosphere

private theorem eq_of_displacement (p q r : ℤ × ℤ) (hq : HexAdj p q) (hr : HexAdj p r)
    (he : decide (p.1 = q.1) = decide (p.1 = r.1))
    (hx : decide (p.1 < q.1) = decide (p.1 < r.1))
    (hy : decide (p.2 < q.2) = decide (p.2 < r.2)) : q = r := by
  simp only [decide_eq_decide] at he hx hy
  rcases hq with ⟨h0, h1|h1⟩ | ⟨h0,⟨hp0,h1⟩|⟨hp0,h1⟩⟩ <;>
    rcases hr with ⟨h2, h3|h3⟩ | ⟨h2,⟨hp1,h3⟩|⟨hp1,h3⟩⟩ <;>
    apply Prod.ext <;> omega

private theorem count_pos (n : ℕ) : 0 < a n := by
  let code (w : SAW n) (i : Fin n) : Bool × Bool × Bool :=
    (decide ((w.val i.castSucc).1 = (w.val i.succ).1),
     decide ((w.val i.castSucc).1 < (w.val i.succ).1),
     decide ((w.val i.castSucc).2 < (w.val i.succ).2))
  have hi : Function.Injective code := by
    intro w v eq
    apply Subtype.ext
    funext j
    induction j using Fin.induction with
    | zero => exact w.property.1.trans v.property.1.symm
    | succ i ih =>
      have hc := congrFun eq i
      have he := congrArg Prod.fst hc
      have hx := congrArg Prod.fst (congrArg Prod.snd hc)
      have hy := congrArg Prod.snd (congrArg Prod.snd hc)
      dsimp [code] at he hx hy
      rw [ih] at he hx hy
      exact eq_of_displacement _ _ _ (ih ▸ w.property.2.2 i) (v.property.2.2 i) he hx hy
  let : Finite (SAW n) := Finite.of_injective _ hi
  have straight : (fun i : Fin (n+1) => ((i:ℤ), (0:ℤ))) ∈ SAW n := by
    refine ⟨by simp, ?_, ?_⟩
    · intro i j h
      have hj : (i.val : ℤ) = (j.val : ℤ) := congrArg Prod.fst h
      exact Fin.ext (by exact_mod_cast hj)
    · intro i
      exact Or.inl ⟨rfl, Or.inl (by simp)⟩
  let : Nonempty (SAW n) := ⟨⟨_,straight⟩⟩
  exact Nat.card_pos

private theorem extensions_eq (n : ℕ) : a (n+1) = Nat.card
    {t : SAW n × (ℤ × ℤ) // HexAdj (t.1.val (Fin.last n)) t.2 ∧ t.2 ∉ Set.range t.1.val} := by
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective (fun t => (⟨Fin.snoc t.val.1.val t.val.2, by
    refine ⟨?_, Fin.snoc_injective_of_injective t.val.1.property.2.1 t.property.2, ?_⟩
    · change Fin.snoc (α := fun _ => ℤ × ℤ) t.val.1.val t.val.2 (0 : Fin (n+1)).castSucc = _
      rw [Fin.snoc_castSucc, t.val.1.property.1]
    · intro i
      induction i using Fin.lastCases with
      | last => simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc] using t.property.1
      | cast j => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using t.val.1.property.2.2 j⟩ : SAW (n+1)))
  constructor
  · intro x y he
    have H := congrArg Subtype.val he
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simpa using congrFun H i.castSucc
    · simpa using congrFun H (Fin.last _)
  · intro w
    let pref : SAW n := ⟨Fin.init w.val, w.property.1,
      w.property.2.1.comp (Fin.castSucc_injective _), fun i => w.property.2.2 i.castSucc⟩
    let z := w.val (Fin.last (n+1))
    have endAdjacent : HexAdj (pref.val (Fin.last n)) z := w.property.2.2 (Fin.last n)
    have fresh : z ∉ Set.range pref.val := by
      rintro ⟨i,hi⟩
      exact Fin.ne_of_lt i.castSucc_lt_last (w.property.2.1 hi)
    refine ⟨⟨(pref,z),endAdjacent,fresh⟩,Subtype.ext ?_⟩
    exact Fin.snoc_init_self w.val

end HoneycombAtmosphere

theorem OMA.solution : OMA.R_oeis_a001668_R1.H1 :=
  fun n => ⟨HoneycombAtmosphere.count_pos n, HoneycombAtmosphere.extensions_eq n⟩
