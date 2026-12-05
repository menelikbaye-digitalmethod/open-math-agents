import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1

/-!
A terminal network gives two affine binary incidence systems. Count homogeneous
solutions inside a chosen support before summing over supports of the same size.
This retains a single path or cycle even when several witnesses have equal length.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R1
open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V),
    x ≠ y → ¬ G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    (∀ (S : Set V), S.Nonempty → Sᶜ.Nonempty → ∀ a b : V,
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b))) →
    ∃ (b : Bool) (S : Finset (Sym2 V)) (k : ℕ), 2 ≤ k ∧ S ⊆ G.edgeFinset ∧
      (∀ v : V, Odd (S.filter fun e => v ∈ e).card ↔ b = true ∧ (v = x ∨ v = y)) ∧
      (S.powerset.filter fun T => ∀ v : V, Even (T.filter fun e => v ∈ e).card).card % (if b then 2 else 4) =
        (if b then 1 else 2) ∧
      S.card + (if b then 2 else 0) = 2^k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V),
    x ≠ y → G.degree x = 2 → G.degree y = 2 → (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    ∀ (b : Bool) (S : Finset (Sym2 V)), S ⊆ G.edgeFinset →
      (∀ v : V, Odd (S.filter fun e => v ∈ e).card ↔ b = true ∧ (v = x ∨ v = y)) →
      ∃ cs : List ℕ,
        (∀ d ∈ cs, ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = d) ∧
        (S.powerset.filter fun T => ∀ v : V, Even (T.filter fun e => v ∈ e).card).card = 2^cs.length ∧
        (if b then ∃ p : G.Walk x y, p.IsPath ∧ S.card = p.length + cs.sum
         else S.card = cs.sum)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1.H1 := by
  intro binary decomp V G _ _ x y hxy hna hx hy hdeg hcut
  obtain ⟨b, S, k, hk, hS, hbd, hz, hlen⟩ :=
    binary V G x y hxy hna hx hy hdeg hcut
  obtain ⟨cs, cycles, count, size⟩ :=
    decomp V G x y hxy hx hy hdeg b S hS hbd
  rw [count] at hz
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hz hlen size
    cases cs with
    | nil => norm_num at hz
    | cons d ds =>
      cases ds with
      | nil =>
        obtain ⟨v, c, hc, hd⟩ := cycles d (by simp)
        exact Or.inl ⟨k, v, c, hk, hc, by simpa [hd, ← hlen] using size.symm⟩
      | cons f fs =>
        simp only [List.length_cons, pow_succ] at hz
        omega
  | true =>
    simp only [↓reduceIte] at hz hlen size
    cases cs with
    | nil =>
      obtain ⟨p, hp, hs⟩ := size
      exact Or.inr ⟨k, p, hk, hp, by simpa [hs] using hlen⟩
    | cons d ds =>
      simp only [List.length_cons, pow_succ] at hz
      omega

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R1
