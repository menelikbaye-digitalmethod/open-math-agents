import OMAStatements.S_mo_219521
import Mathlib

open OMA.S_mo_219521

def OMA.wDB : List Bool := [false,true,true,false,false,false,false,true,false,false,true,true,true,true,false,true]

set_option maxRecDepth 100000 in
theorem OMA.keyDB : ∀ c : Fin 8 → Bool, ¬ (IsDeBruijn 1 (fun i => if h : i < 8 then c ⟨i,h⟩ else false) ∧ IsDeBruijn 2 (fun i => if h : i < 8 then c ⟨i,h⟩ else false) ∧ IsDeBruijn 3 (fun i => if h : i < 8 then c ⟨i,h⟩ else false)) := by
  unfold IsDeBruijn; decide

theorem OMA.p1DB : ¬ ∃ b : ℕ → Bool, IsDeBruijn 1 b ∧ IsDeBruijn 2 b ∧ IsDeBruijn 3 b := by
  rintro ⟨b, h1, h2, h3⟩
  have e : ∀ n ≤ 3, IsDeBruijn n b ↔ IsDeBruijn n (fun i => if h : i < 8 then (fun k : Fin 8 => b k) ⟨i,h⟩ else false) := by
    intro n hn
    unfold IsDeBruijn
    have : ∀ i : ℕ, i % 2 ^ n < 8 := fun i => lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by
      calc 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hn
        _ = 8 := by norm_num)
    simp only [this, dite_true]
  exact OMA.keyDB (fun k : Fin 8 => b k) ⟨(e 1 (by norm_num)).1 h1, (e 2 (by norm_num)).1 h2, (e 3 (by norm_num)).1 h3⟩

set_option maxRecDepth 100000 in
theorem OMA.p2DB : IsDeBruijn 1 (fun i => OMA.wDB.getD i false) ∧ IsDeBruijn 2 (fun i => OMA.wDB.getD i false) ∧ IsDeBruijn 4 (fun i => OMA.wDB.getD i false) := by
  unfold IsDeBruijn OMA.wDB; decide

theorem OMA.solution : type_of% @OMA.S_mo_219521.main := by
  exact ⟨OMA.p1DB, ⟨fun i => OMA.wDB.getD i false, OMA.p2DB⟩⟩
