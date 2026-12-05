import OMAStatements.S_mo_215343
import Mathlib

open OMA.S_mo_215343

instance OMA.instDecMatch (n : ℕ) (s t : Fin (2 * n - 1) → Bool) : Decidable (Match n s t) := by
  unfold Match; infer_instance

theorem OMA.bound (n m : ℕ) (cls : (Fin (2 * n - 1) → Bool) → ℕ) (hlt : ∀ s, cls s < m)
    (hm : ∀ s t, cls s = cls t → Match n s t) (S : Finset (Fin (2 * n - 1) → Bool))
    (hS : Independent n S) : S.card ≤ m := by
  have hinj : Set.InjOn cls S := by
    intro s hs t ht h
    by_contra hne
    exact hS s hs t ht hne (hm s t h)
  calc S.card = (S.image cls).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card (by
        intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨s, _, rfl⟩ := hx
        exact Finset.mem_range.mpr (hlt s))
    _ = m := Finset.card_range m

theorem OMA.lower (n m : ℕ) (f : Fin m → (Fin (2 * n - 1) → Bool)) (hf : Function.Injective f)
    (hi : ∀ i j, i ≠ j → ¬ Match n (f i) (f j)) :
    m ∈ {k | ∃ S, Independent n S ∧ S.card = k} := by
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro s hs t ht hne
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hs ht
    obtain ⟨i, rfl⟩ := hs
    obtain ⟨j, rfl⟩ := ht
    exact hi i j (fun h => hne (h ▸ rfl))
  · rw [Finset.card_image_of_injective _ hf]; simp

def OMA.cls1 (s : Fin (2 * 1 - 1) → Bool) : ℕ := if s ⟨0, by decide⟩ then 1 else 0

def OMA.cls2 (s : Fin (2 * 2 - 1) → Bool) : ℕ :=
  match countArray 2 s 0, countArray 2 s 1 with
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 2
  | _, _ => 3

def OMA.cls3 (s : Fin (2 * 3 - 1) → Bool) : ℕ :=
  match countArray 3 s 0, countArray 3 s 1, countArray 3 s 2 with
  | 0,0,0 => 0 | 0,0,1 => 1 | 1,0,0 => 2 | 1,0,1 => 3 | 0,1,_ => 4 | _,1,0 => 5
  | a,b,c => if 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c then 6 else if (a=1 ∧ c ≥ 2) ∨ (a,b,c) = (2,1,2) then 7
      else if (c = 1 ∧ a ≥ 2) then 8 else 9

def OMA.f1 : Fin 2 → (Fin (2 * 1 - 1) → Bool) := ![![false], ![true]]
def OMA.f2 : Fin 4 → (Fin (2 * 2 - 1) → Bool) :=
  ![![false,false,false], ![false,false,true], ![true,false,false], ![true,true,true]]
def OMA.f3 : Fin 10 → (Fin (2 * 3 - 1) → Bool) :=
  ![![false,false,false,false,false], ![true,false,false,false,true],
    ![true,false,false,false,false], ![false,false,false,false,true],
    ![false,true,false,false,false], ![false,false,false,true,true],
    ![true,true,true,true,true], ![true,true,true,false,false],
    ![false,false,true,true,true], ![false,true,false,false,true]]

theorem OMA.solution : type_of% @OMA.S_mo_215343.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact OMA.lower 1 2 OMA.f1 (by decide) (by decide)
  · rintro k ⟨S, hS, rfl⟩
    exact OMA.bound 1 2 OMA.cls1 (by decide) (by decide) S hS
  · exact OMA.lower 2 4 OMA.f2 (by decide) (by decide)
  · rintro k ⟨S, hS, rfl⟩
    exact OMA.bound 2 4 OMA.cls2 (by decide) (by decide) S hS
  · exact OMA.lower 3 10 OMA.f3 (by decide) (set_option maxRecDepth 100000 in by decide)
  · rintro k ⟨S, hS, rfl⟩
    exact OMA.bound 3 10 OMA.cls3 (set_option maxRecDepth 100000 in by decide)
      (set_option maxRecDepth 100000 in by decide) S hS
