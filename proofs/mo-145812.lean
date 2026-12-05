import OMAStatements.S_mo_145812
import Mathlib
open OMA.S_mo_145812
private abbrev F (X Y : ModuleCat.{0} ℚ) : Rep := ⟨X, ModuleCat.of ℚ (X × Y), LinearMap.inl ℚ X Y⟩
private theorem freeP (X Y : ModuleCat.{0} ℚ) : Proj (F X Y) := by
  intro A B e he f
  obtain ⟨sx, hx⟩ := e.x.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr he.1)
  obtain ⟨sy, hy⟩ := e.y.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr he.2)
  let u := sx.comp f.x
  let v := sy.comp (f.y.comp (LinearMap.inr ℚ X Y))
  refine ⟨⟨u, (A.d.comp u).coprod v, by ext t; simp [F]⟩, ?_, ?_⟩
  · change e.x.comp (sx.comp f.x) = _
    rw [← LinearMap.comp_assoc, hx, LinearMap.id_comp]
  · apply LinearMap.ext
    rintro ⟨a,b⟩
    change e.y (A.d (u a) + v b) = f.y (a,b)
    rw [map_add, show e.y (A.d (u a)) = B.d (e.x (u a)) from DFunLike.congr_fun e.comm _, show e.x (u a) = f.x a from DFunLike.congr_fun hx _, show e.y (v b) = f.y (0,b) from DFunLike.congr_fun hy _, ← show f.y (a,0) = B.d (f.x a) from DFunLike.congr_fun f.comm _, ← map_add]
    congr 1 <;> ext <;> simp
private abbrev Z := Fin 0 → ℚ
private abbrev K (M : Rep) : Rep := ⟨ModuleCat.of ℚ Z, M.X, 0⟩
private theorem kp (M : Rep) : Proj (K M) := by
  intro A B e he f
  obtain ⟨s,h⟩ := e.y.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr he.2)
  refine ⟨⟨0,s.comp f.y,by simp [K]⟩, ?_, ?_⟩
  · apply LinearMap.ext; intro a; rw [Subsingleton.elim a 0]; simp
  · change e.y.comp (s.comp f.y) = _
    rw [← LinearMap.comp_assoc,h,LinearMap.id_comp]
theorem OMA.solution : type_of% @OMA.S_mo_145812.main := by
  constructor
  · intro M
    let p : Mor (F M.X M.Y) M := ⟨LinearMap.id,M.d.coprod LinearMap.id,by ext; simp [F]⟩
    let i : Mor (K M) (F M.X M.Y) := ⟨0,LinearMap.id.prod (-M.d),by simp [F,K]⟩
    refine ⟨_,_,i,p,kp M,freeP _ _,⟨fun a => ⟨a,rfl⟩,fun b => ⟨(0,b),by simp [p]⟩⟩,fun _ _ _ => Subsingleton.elim ..,fun a b h => congrArg Prod.fst h, ?_, ?_⟩
    · simp [i,p]
    · apply Submodule.ext; rintro ⟨a,b⟩
      change (∃ t, (t,-M.d t) = (a,b)) ↔ M.d a + b = 0
      constructor
      · rintro ⟨t,h⟩; cases h; simp
      · intro h; exact ⟨a,Prod.ext rfl (by dsimp; exact neg_eq_of_add_eq_zero_right h)⟩
  · rintro ⟨Q,P,i,p,hP,hp,hx,hy,_,h⟩
    have inj : Function.Injective p.y := LinearMap.ker_eq_bot.mp (by simpa [hy] using h.symm)
    haveI : Subsingleton S.Y := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
    let T : Rep := ⟨ModuleCat.of ℚ ℚ,ModuleCat.of ℚ ℚ,LinearMap.id⟩
    let e : Mor T S := ⟨LinearMap.id,0,by change (0 : ℚ →ₗ[ℚ] (Fin 0 → ℚ)).comp LinearMap.id = (0 : ℚ →ₗ[ℚ] (Fin 0 → ℚ)).comp LinearMap.id; rfl⟩
    obtain ⟨g,hg,_⟩ := hP T S e ⟨fun a => ⟨a,rfl⟩,fun b => ⟨0,Subsingleton.elim ..⟩⟩ p
    obtain ⟨a,ha⟩ := hp.1 (1 : ℚ)
    have dz : P.d a = 0 := inj (Subsingleton.elim ..)
    have hh := DFunLike.congr_fun g.comm a
    change g.y (P.d a) = g.x a at hh
    rw [dz,map_zero] at hh
    have hh' := DFunLike.congr_fun hg a
    change g.x a = p.x a at hh'
    exact zero_ne_one (hh.trans (hh'.trans ha))
