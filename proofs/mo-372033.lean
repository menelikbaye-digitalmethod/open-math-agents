import OMAStatements.S_mo_372033
import Mathlib

namespace OMA

inductive M5 : Type
  | bot | a1 | a2 | a3 | a4 | a5 | top
  deriving DecidableEq

instance instFintypeM5 : Fintype M5 where
  elems := {M5.bot, M5.a1, M5.a2, M5.a3, M5.a4, M5.a5, M5.top}
  complete x := by cases x <;> decide

def M5.leB : M5 → M5 → Bool
  | .bot, _ => true
  | _, .top => true
  | a, b => decide (a = b)

def M5.sup : M5 → M5 → M5
  | .bot, b => b
  | a, .bot => a
  | .top, _ => .top
  | _, .top => .top
  | a, b => if a = b then a else .top

def M5.inf : M5 → M5 → M5
  | .top, b => b
  | a, .top => a
  | .bot, _ => .bot
  | _, .bot => .bot
  | a, b => if a = b then a else .bot

instance instLatticeM5 : Lattice M5 where
  le a b := M5.leB a b = true
  le_refl a := by cases a <;> decide
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  sup := M5.sup
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  inf := M5.inf
  inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  le_inf a b c := by cases a <;> cases b <;> cases c <;> decide

instance instDecLEM5 : DecidableLE M5 := fun a b =>
  inferInstanceAs (Decidable (M5.leB a b = true))

instance instBoundedM5 : BoundedOrder M5 where
  top := .top
  le_top a := by cases a <;> rfl
  bot := .bot
  bot_le a := by cases a <;> rfl

def nM : M5 → ℕ
  | .a2 => 1
  | .a3 => 1
  | .a4 => 1
  | .a5 => 1
  | _ => 0

theorem key_t : ∀ v t : M5, v ≤ t → nM t ≠ 0 → nM v ≠ 0 → t = v := by decide
theorem key_n : ∀ t : M5, nM t ≤ 1 := by decide
theorem exists_coord : ∀ v : M5, ¬ M5.a1 ≤ v → ∃ t : M5, v ≤ t ∧ nM t ≠ 0 := by decide
theorem no_coord : ∀ v t : M5, M5.a1 ≤ v → v ≤ t → nM t = 0 := by decide
theorem a1_ne_bot : M5.a1 ≠ ⊥ := by decide
theorem a1_ji : ∀ a b : M5, a ⊔ b = M5.a1 → a = M5.a1 ∨ b = M5.a1 := by decide
theorem dims : ¬ (OMA.S_mo_372033.totalDim nM ≤
    OMA.S_mo_372033.totalDim (OMA.S_mo_372033.topMult (L := M5))) := by decide

end OMA

namespace OMA
open OMA.S_mo_372033

theorem topMult_top : topMult (L := M5) ⊤ = 1 := if_pos rfl

def c0 (v : M5) : Idx (topMult (L := M5)) v :=
  ⟨⟨⊤, le_top⟩, ⟨0, by rw [topMult_top]; norm_num⟩⟩

theorem idx_top_eq (v : M5) (j : Idx (topMult (L := M5)) v) : j = c0 v := by
  rcases j with ⟨⟨t, ht⟩, ⟨kv, hkv⟩⟩
  have htop : t = ⊤ := by
    by_contra hne
    have h0 : topMult (L := M5) t = 0 := if_neg hne
    rw [h0] at hkv; omega
  subst htop
  have hk : kv = 0 := by rw [topMult_top] at hkv; omega
  subst hk
  rfl

noncomputable def gAt (v : M5) : (Idx (topMult (L := M5)) v → ℚ) →ₗ[ℚ] (Idx nM v → ℚ) where
  toFun z := fun _ => z (c0 v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def g : Arrow ℚ (topMult (L := M5)) nM where
  atV := gAt
  commutes := fun _ _ => rfl

theorem g_ker : ∀ (v : M5) (a : Idx (topMult (L := M5)) v → ℚ),
    g.atV v a = 0 ↔ M5.a1 ≤ v ∨ a = 0 := by
  intro v a
  constructor
  · intro h
    by_cases hx : M5.a1 ≤ v
    · exact Or.inl hx
    · right
      obtain ⟨t, hvt, hnt⟩ := exists_coord v hx
      have h0 : a (c0 v) = 0 := congrFun h ⟨⟨t, hvt⟩, ⟨0, Nat.pos_of_ne_zero hnt⟩⟩
      funext j
      rw [idx_top_eq v j]
      exact h0
  · rintro (hx | rfl)
    · funext j
      obtain ⟨⟨t, ht⟩, ⟨kv, hkv⟩⟩ := j
      exfalso
      have h0 := no_coord v t hx ht
      rw [h0] at hkv; omega
    · exact map_zero _

theorem g_socle : hitsSocle g := by
  intro v z hz
  by_cases hv : nM v = 0
  · have hz0 : z = 0 := by
      funext j
      show z j = 0
      refine hz j ?_
      intro h
      obtain ⟨⟨t, ht⟩, ⟨kv, hkv⟩⟩ := j
      change t = v at h
      subst h
      rw [hv] at hkv; omega
    exact ⟨0, by rw [hz0]; exact map_zero _⟩
  · have uniq : ∃ jv : Idx nM v, ∀ j : Idx nM v, j = jv := by
      refine ⟨⟨⟨v, le_refl v⟩, ⟨0, Nat.pos_of_ne_zero hv⟩⟩, ?_⟩
      intro j
      obtain ⟨⟨t, ht⟩, ⟨kv, hkv⟩⟩ := j
      change kv < nM t at hkv
      have htv : t = v := key_t v t ht (by omega) hv
      subst htv
      have hk : kv = 0 := by have := key_n t; omega
      subst hk
      rfl
    obtain ⟨jv, hjv⟩ := uniq
    refine ⟨fun _ => z jv, ?_⟩
    funext j
    show z jv = z j
    rw [← hjv j]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372033.main) := by
  intro h
  exact OMA.dims (h ℚ OMA.M5 OMA.M5.a1 OMA.a1_ne_bot OMA.a1_ji OMA.g
    (OMA.S_mo_372033.Consecutive.start OMA.g OMA.g_ker OMA.g_socle))
