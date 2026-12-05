import Mathlib

/-! # Automorphism group objects
Source: https://mathoverflow.net/questions/17742

Specialization to the cartesian category of at-most-countable sets (arrows are all functions). Its group objects are precisely countable groups. An internal automorphism group acts on G, and maps from a parameter object X into the representing object must classify the X-indexed families of group automorphisms by evaluation of the action.
-/
namespace OMA.S_mo_17742

theorem main : ∀ (G : Type) [Group G] [Countable G],
    ∃ (A : Type) (_ : Group A) (_ : Countable A) (act : A →* MulAut G),
      ∀ (X : Type) [Countable X], Function.Bijective (fun (f : X → A) (x : X) => act (f x)) := by
  sorry

end OMA.S_mo_17742
