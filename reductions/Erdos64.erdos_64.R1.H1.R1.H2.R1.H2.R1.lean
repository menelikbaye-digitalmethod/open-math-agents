import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1

/-! Test the two terminal closings by cyclic repetition and missing consecutive path lengths. -/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H2_R1
open SimpleGraph
open scoped Classical

/-- The cubic conjecture restricted to necklaces of identical terminal networks. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V),
    x ≠ y → ¬ G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    (∀ (S : Set V), S.Nonempty → Sᶜ.Nonempty → ∀ a b : V,
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b))) →
    ∀ t : ℕ, 2 ≤ t → (∀ p : G.Walk x y, p.IsPath → t ≤ 4*(p.length+1)+4) →
      (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) ∨
        ∃ (k : ℕ) (f : Fin t → G.Walk x y), 2 ≤ k ∧
          (∀ i, (f i).IsPath) ∧ (∑ i, ((f i).length + 1)) = 2^k

/-- A wide range of terminal path lengths with two consecutive internal omissions. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V),
    x ≠ y → ¬ G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    (∀ (S : Set V), S.Nonempty → Sᶜ.Nonempty → ∀ a b : V,
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b))) →
    (∃ (p q : G.Walk x y) (j : ℕ), p.IsPath ∧ q.IsPath ∧
      2*p.length < q.length ∧ p.length < j ∧ j+1 < q.length ∧ j ≤ 2*p.length ∧
      ∀ r : G.Walk x y, r.IsPath → r.length ≠ j ∧ r.length ≠ j+1) →
    (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) ∨
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ (p.length + 3 = 2^k ∨ p.length + 4 = 2^k)

theorem dyadic_ceiling (n : ℕ) : ∃ k : ℕ, n+1 ≤ 2^k ∧ 2^k ≤ 2*n+1 := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨k,lo,hi⟩ := ih
    by_cases h : n+2 ≤ 2^k
    · exact ⟨k,h,by omega⟩
    · exact ⟨k+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩

theorem spectrum_spread (S : ℕ → Prop) (a : ℕ) (apos : 0 < a)
    (lower : ∀ s, S s → a ≤ s)
    (rings : ∀ t : ℕ, 2 ≤ t → t ≤ 4*a+4 → ∃ (k : ℕ) (f : Fin t → ℕ),
      (∀ i, S (f i)) ∧ (∑ i, f i) = 2^k) :
    ∃ s, S s ∧ 2*a ≤ s := by
  classical
  by_contra! small
  obtain ⟨e,lo,hi⟩ := dyadic_ceiling ((2*a+1)*a)
  let P := 2^e
  let t := P/a+1
  have quot : 2*a+1 ≤ P/a := (Nat.le_div_iff_mul_le apos).2 (by dsimp [P]; omega)
  have big : 2*a < t := by dsimp [t]; omega
  have ht : 2 ≤ t := by omega
  have rem := Nat.mod_lt P apos
  have div := Nat.div_add_mod P a
  have near : P < t*a ∧ t*a ≤ P+a := by
    dsimp [t]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (P/a) a]
    omega
  have hsmall : P/a < 4*a+4 := (Nat.div_lt_iff_lt_mul apos).2 (by dsimp [P]; nlinarith)
  obtain ⟨k,f,hf,hs⟩ := rings t ht (by dsimp [t]; omega)
  have low : t*a ≤ ∑ i, f i := calc
    t*a = ∑ _ : Fin t, a := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => lower _ (hf i)
  have upper : (∑ i, f i) ≤ t*(2*a-1) := calc
    _ ≤ ∑ _ : Fin t, (2*a-1) := Finset.sum_le_sum fun i _ => by
      have := small (f i) (hf i)
      omega
    _ = _ := by simp
  have mul : t*(2*a-1) + t = 2*(t*a) := by
    calc
      _ = t*((2*a-1)+1) := by ring
      _ = 2*(t*a) := by rw [show 2*a-1+1 = 2*a by omega]; ring
  by_cases hk : k ≤ e
  · have h : 2^k ≤ P := Nat.pow_le_pow_right (by decide) hk
    omega
  · have h : 2^(e+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at h
    change P*2 ≤ 2^k at h
    omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1.H2 := by
  classical
  intro ringCase gapCase V G _ _ x y xy nonadj dx dy degrees cuts
  by_cases hit : (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
  · exact Or.inl hit
  have rings := ringCase V G x y xy nonadj dx dy degrees cuts
  let S : ℕ → Prop := fun s => ∃ p : G.Walk x y, p.IsPath ∧ p.length+1=s
  have hr (t : ℕ) (ht : 2 ≤ t) (bound : ∀ s, S s → t ≤ 4*s+4) : ∃ (k : ℕ) (f : Fin t → ℕ),
      (∀ i, S (f i)) ∧ (∑ i, f i) = 2^k := by
    obtain hc | ⟨k,f,_,hf,he⟩ := rings t ht (fun p hp => bound _ ⟨p,hp,rfl⟩)
    · exact (hit hc).elim
    · exact ⟨k,fun i => (f i).length+1,fun i => ⟨f i,hf i,rfl⟩,he⟩
  have ex : ∃ s, S s := by
    obtain ⟨_,f,hf,_⟩ := hr 2 le_rfl (fun _ _ => by omega)
    exact ⟨_,hf 0⟩
  obtain ⟨p,hp,hpa⟩ := Nat.find_spec ex
  have apos : 0 < Nat.find ex := by omega
  obtain ⟨_,⟨q,hq,rfl⟩,large⟩ := spectrum_spread S (Nat.find ex) apos
    (fun s hs => Nat.find_min' ex hs) (fun t ht hb => hr t ht (fun s hs => by
      have := Nat.find_min' ex hs
      omega))
  obtain ⟨k,plo,phi⟩ := dyadic_ceiling (p.length+2)
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at plo <;> omega
  let j := 2^k-4
  by_cases direct : ∃ r : G.Walk x y, r.IsPath ∧
      (r.length+3=2^k ∨ r.length+4=2^k)
  · obtain ⟨r,hr',he⟩ := direct
    exact Or.inr ⟨k,r,hk,hr',he⟩
  · have miss3 (r : G.Walk x y) (h : r.IsPath) : r.length+3 ≠ 2^k :=
      fun he => direct ⟨r,h,Or.inl he⟩
    have miss4 (r : G.Walk x y) (h : r.IsPath) : r.length+4 ≠ 2^k :=
      fun he => direct ⟨r,h,Or.inr he⟩
    have hp3 := miss3 p hp
    have hp4 := miss4 p hp
    have hq3 := miss3 q hq
    have evenP : 2 ∣ 2^k := by
      cases k with
      | zero => omega
      | succ k => simp [pow_succ]
    obtain ⟨b,hb⟩ := evenP
    have hj : j+4=2^k := by dsimp only [j]; omega
    apply gapCase V G x y xy nonadj dx dy degrees cuts
    refine ⟨p,q,j,hp,hq,by omega,by omega,by omega,by omega,?_⟩
    intro r h
    have h3 := miss3 r h
    have h4 := miss4 r h
    constructor <;> omega

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H2_R1
