import OMAStatements.S_mo_444956
import Mathlib
open OMA.S_mo_444956
private def frame {G : Type*} [Group G] (b : G) : Bool → G
  | false => 1
  | true => b
private theorem normalForm {G : Type*} [Group G] (F : MarkedMap G) (i j : Bool) (n : ℤ) : F.mon i j n = (frame (F.mon false true 0) i)⁻¹ * F.mon false false 1 ^ n * frame (F.mon false true 0) j := by
  let f : Multiplicative ℤ →* G :=
    { toFun := fun x => F.mon false false x.toAdd
      map_one' := F.id_mon false
      map_mul' := fun x y => F.comp_mon false false false x.toAdd y.toAdd }
  have hp : F.mon false false n = F.mon false false 1 ^ n := by
    simpa [f] using f.map_zpow (Multiplicative.ofAdd (1 : ℤ)) n
  have h (t : Bool) : F.mon false t 0 = frame (F.mon false true 0) t := by cases t <;> simp [frame,F.id_mon]
  have h₁ := F.comp_mon false i j 0 n
  have h₂ := F.comp_mon false false j n 0
  rw [zero_add,h i] at h₁
  rw [add_zero,hp,h j] at h₂
  calc
    _ = (frame (F.mon false true 0) i)⁻¹ * (frame (F.mon false true 0) i * F.mon i j n) := by simp
    _ = _ := by rw [← h₁,h₂,mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_444956.main := by
  intro G _ _
  constructor
  · constructor
    · intro F H eq
      have ha := congrArg Prod.fst eq
      have hb := congrArg Prod.snd eq
      change F.mon false false 1 = H.mon false false 1 at ha
      change F.mon false true 0 = H.mon false true 0 at hb
      have hm : F.mon = H.mon := by
        funext i j n
        rw [normalForm F, normalForm H, ha, hb]
      cases F; cases H; congr
    · rintro ⟨a,b⟩
      refine ⟨{ mon := fun i j n => (frame b i)⁻¹ * a ^ n * frame b j
                id_mon := by simp
                comp_mon := by intros; simp [zpow_add,mul_assoc] }, ?_⟩
      simp [frame]
  · intro F
    simpa [frame] using normalForm F true true 1
