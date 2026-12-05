import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R3
open SimpleGraph Finset
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V),
    x ≠ y → ¬ G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    (∀ (S : Set V), S.Nonempty → Sᶜ.Nonempty → ∀ a b : V,
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b))) →
    ∃ (k d : ℕ) (a b : V) (S : Finset (Sym2 V)), 2 ≤ k ∧ a ≠ b ∧
      (∀ e ∈ S, e ∈ G.edgeSet) ∧ S.card = d ∧
      (∀ v, (S.filter (fun e => v ∈ e)).card ≤ 3) ∧
      (S.filter (fun e => a ∈ e)).card ≤ 2 ∧ (S.filter (fun e => b ∈ e)).card ≤ 2 ∧
      (∑ T ∈ S.powerset, (Matrix.of (fun i j : V => if s(i,j) ∈ T then (1 : ZMod 2) else 0) ^ d) a b) ≠ 0 ∧
      ((G.Adj b a ∧ d + 1 = 2^k) ∨ (a = x ∧ b = y ∧ d + 2 = 2^k))

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] (a b : V) (S : Finset (Sym2 V)),
    a ≠ b → (∀ e ∈ S, e ∈ G.edgeSet) →
    (∀ v, (S.filter (fun e => v ∈ e)).card ≤ 3) →
    (S.filter (fun e => a ∈ e)).card ≤ 2 → (S.filter (fun e => b ∈ e)).card ≤ 2 →
    (∑ T ∈ S.powerset, (Matrix.of (fun i j : V => if s(i,j) ∈ T then (1 : ZMod 2) else 0) ^ S.card) a b) ≠ 0 →
    ∃ p : G.Walk a b, p.IsPath ∧ p.length = S.card

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ V G instV instG x y hxy hn hx hy hi hc
  obtain ⟨k,d,a,b,S,hk,hab,he,hs,hv,ha,hb,hm,alt⟩ :=
    h₁ V G x y hxy hn hx hy hi hc
  subst d
  obtain ⟨p,hp,hlen⟩ := h₂ V G a b S hab he hv ha hb hm
  rcases alt with ⟨edge,hd⟩ | ⟨rfl,rfl,hd⟩
  · refine Or.inl ⟨k,b,.cons edge p,hk,?_,?_⟩
    · apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      refine ⟨?_,?_⟩
      · simpa using hp
      · have bound : 2^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
        simp only [Walk.length_cons]
        omega
    · simpa [hlen] using hd
  · exact Or.inr ⟨k,p,hk,hp,by omega⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R3
