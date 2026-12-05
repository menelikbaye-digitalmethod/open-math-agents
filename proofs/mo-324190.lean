import OMAStatements.S_mo_324190
import Mathlib
open CategoryTheory Opposite OMA.S_mo_324190

theorem OMA.solution : type_of% @OMA.S_mo_324190.main := by
  intro C inst K H I S
  let mk (c : H.obj (op K)) : Op K H := ⟨fun _ a => H.map a.op c, by intro X Y f a; simp⟩
  constructor
  · intro h c d he
    have ht : mk c = mk d := h he
    have hz := congrArg (fun t : Op K H => t.val K (𝟙 K)) ht
    simpa [mk] using hz
  · intro h t u he
    have rule (v : Op K H) (X : C) (a : X ⟶ K) : v.val X a = H.map a.op (v.val K (𝟙 K)) := by simpa using v.property X K a (𝟙 K)
    have hz : t.val K (𝟙 K) = u.val K (𝟙 K) := by
      apply h
      funext j a
      change H.map a.op _ = H.map a.op _
      rw [← rule t, ← rule u]
      exact congrFun (congrFun he j) a
    apply Subtype.ext
    funext X a
    rw [rule t, rule u, hz]
