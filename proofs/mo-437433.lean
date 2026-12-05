import OMAStatements.S_mo_437433
import Mathlib
open OMA.S_mo_437433
namespace WriterExample
private def W (n : ℕ) : M where
 F X := ZMod n × X
 pure x := (0,x)
 bind x f := (x.1 + (f x.2).1, (f x.2).2)
 left := by intros; simp
 right := by intros; simp
 assoc := by intros; simp [add_assoc]
private def law (act : ZMod 2 → ZMod 3 → ZMod 3) (h0 : ∀ b, act 0 b = b) (hz : ∀ a, act a 0 = 0) (ha : ∀ a b c, act (a+b) c = act a (act b c)) (hb : ∀ a b c, act a (b+c) = act a b + act a c) : Law (W 2) (W 3) where
 d x := (act x.1 x.2.1,x.1,x.2.2)
 natural := by intro X Y f x; simp [M.map,W]
 unitS := by intro X x; simp [M.map,W,h0]
 unitT := by rintro X ⟨a,x⟩; simp [M.map,W,hz]
 mulS := by intro X x; simp [M.map,M.join,W,ha]
 mulT := by intro X x; simp [M.map,M.join,W,hb]
private def A := law (fun _ b => b) (by simp) (by simp) (by simp) (by simp)
private def B := law (fun a b => if a = 0 then b else -b) (by decide) (by decide) (by decide) (by decide)
private def op {S T : M} (l : Law S T) (x y : T.F (S.F PUnit)) := l.seq x (fun _ => y)
private theorem comm (x y : (W 3).F ((W 2).F PUnit)) : op A x y = op A y x := by
 rcases x with ⟨a,b,⟨⟩⟩; rcases y with ⟨c,d,⟨⟩⟩; simp [op,Law.seq,A,law,W,M.map,M.join,add_comm]
end WriterExample
open WriterExample
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437433.main) := by
 rintro ⟨t,h⟩
 obtain ⟨P,hP,⟨i⟩⟩ := h _ _ A
 obtain ⟨Q,hQ,⟨j⟩⟩ := h _ _ B
 rw [hP] at hQ
 cases hQ
 have hc (x y : P.F PUnit) : P.bind x (fun _ => y) = P.bind y (fun _ => x) := by
  obtain ⟨a,rfl⟩ := (i.e _).surjective x
  obtain ⟨b,rfl⟩ := (i.e _).surjective y
  exact (i.bind a (fun _ => b)).symm.trans ((congrArg (i.e _) (comm a b)).trans (i.bind b (fun _ => a)))
 let x : (W 3).F ((W 2).F PUnit) := (0,1,PUnit.unit)
 let y : (W 3).F ((W 2).F PUnit) := (1,0,PUnit.unit)
 have he : op B x y = op B y x := (j.e _).injective ((j.bind x (fun _ => y)).trans ((hc _ _).trans (j.bind y (fun _ => x)).symm))
 have he' := congrArg (Prod.fst : ZMod 3 × (ZMod 2 × PUnit) → ZMod 3) he
 exact (by decide : (2 : ZMod 3) ≠ 1) he'
