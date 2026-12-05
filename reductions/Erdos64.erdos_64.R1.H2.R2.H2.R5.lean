import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2

/-! Reduction by incidence walks with forced adjacent polygon turns. -/
namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R5
open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 4) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ v : V, (∃ a b, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v) ∧
      ∃ f : Fin 5 ↪ V, f 0 = v ∧ ∀ j : Fin 5,
        G.Adj (f j) (f (j+1)) ∧ ¬ ∃ z, G.Adj (f j) z ∧ G.Adj z (f (j+1))) →
    ∃ (N : ℕ) (B : SimpleGraph (Fin N)) (w : ℕ → Fin N),
      (∀ t, B.Adj (w t) (w (t+1))) ∧ (∀ t, w t ≠ w (t+2)) ∧
      ∀ i d : ℕ, 2 ≤ d → B.Adj (w i) (w (i+d)) →
        (∀ a b, a < b → b ≤ d → w (i+a) ≠ w (i+b)) →
        (∀ a b, a+1 < b → b ≤ d → B.Adj (w (i+a)) (w (i+b)) → a = 0 ∧ b = d) →
        ∀ m : ℕ, d+2 ≤ m → m ≤ 2*(d+1) → cycleGraph m ⊑ G

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 4) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∃ v : V, ¬ ((∃ a b, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v) ∧
      ∃ f : Fin 5 ↪ V, f 0 = v ∧ ∀ j : Fin 5,
        G.Adj (f j) (f (j+1)) ∧ ¬ ∃ z, G.Adj (f j) z ∧ G.Adj z (f (j+1)))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- A shortest closing edge cuts out an induced cycle and preserves every
interior transition of the given nonbacktracking infinite walk. -/
theorem window {V : Type*} [Finite V] (G : SimpleGraph V) (w : ℕ → V)
    (step : ∀ t, G.Adj (w t) (w (t+1)))
    (turn : ∀ t, w t ≠ w (t+2)) :
    ∃ i d : ℕ, 2 ≤ d ∧ G.Adj (w i) (w (i+d)) ∧
      (∀ a b, a < b → b ≤ d → w (i+a) ≠ w (i+b)) ∧
      (∀ a b, a+1 < b → b ≤ d → G.Adj (w (i+a)) (w (i+b)) →
        a = 0 ∧ b = d) := by
  classical
  have rep : ∃ a b : ℕ, a < b ∧ w a = w b := by
    by_contra! hn
    have inj : Function.Injective w := by
      intro a b he
      rcases lt_trichotomy a b with h | h | h
      · exact False.elim (hn a b h he)
      · exact h
      · exact False.elim (hn b a h he.symm)
    have hfin : Finite ℕ := Finite.of_injective w inj
    first
    | exact not_finite hfin
    | exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ) hfin
    | exact (inferInstance : Infinite ℕ).not_finite hfin
    | exact?
  obtain ⟨a,b,hab,he⟩ := rep
  have h1 : b ≠ a+1 := by
    rintro rfl
    exact (step a).ne he
  have h2 : b ≠ a+2 := by
    rintro rfl
    exact turn a he
  let P := fun d : ℕ => 2 ≤ d ∧ ∃ i, G.Adj (w i) (w (i+d))
  have hex : ∃ d, P d := by
    refine ⟨b-(a+1), ?_⟩
    constructor
    · omega
    · refine ⟨a+1, ?_⟩
      rw [show a+1+(b-(a+1))=b by omega, ← he]
      exact (step a).symm
  let d := Nat.find hex
  obtain ⟨hd,i,hi⟩ := Nat.find_spec hex
  have small : ∀ t l, 2 ≤ l → l < d → ¬ G.Adj (w t) (w (t+l)) := by
    intro t l hl hs h
    exact (Nat.find_min hex hs) ⟨hl,t,h⟩
  refine ⟨i,d,hd,hi,?_,?_⟩
  · intro a b hab hb he
    have h1 : b ≠ a+1 := by
      rintro rfl
      exact (step (i+a)).ne (by simpa [Nat.add_assoc] using he)
    have h2 : b ≠ a+2 := by
      rintro rfl
      exact turn (i+a) (by simpa [Nat.add_assoc] using he)
    apply small (i+a+1) (b-(a+1)) (by omega) (by omega)
    rw [show i+a+1+(b-(a+1))=i+b by omega, ← he]
    exact (step (i+a)).symm
  · intro a b hab hb h
    by_contra hn
    apply small (i+a) (b-a) (by omega) (by omega)
    simpa [show i+a+(b-a)=i+b by omega] using h


private theorem nextPower (n : ℕ) (hn : 2 ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧ n < 2^k ∧ 2^k ≤ 2*n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 2 ≤ n
    · obtain ⟨k,hk,hlo,hhi⟩ := ih h
      by_cases eq : 2^k = n+1
      · refine ⟨k+1, by omega, ?_, ?_⟩ <;> rw [pow_succ,eq] <;> omega
      · exact ⟨k,hk,by omega,by omega⟩
    · have : n = 1 := by omega
      subst n
      exact ⟨2,by decide,by decide,by decide⟩

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2.H2 := by
  intro build residual V G _ _ ne reg square
  classical
  by_cases allPorts : (∀ v : V, (∃ a b, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v) ∧
      ∃ f : Fin 5 ↪ V, f 0 = v ∧ ∀ j : Fin 5,
        G.Adj (f j) (f (j+1)) ∧ ¬ ∃ z, G.Adj (f j) z ∧ G.Adj z (f (j+1)))
  · obtain ⟨N,B,w,step,turn,lift⟩ := build V G ne reg square allPorts
    obtain ⟨i,d,hd,close,inj,noChord⟩ := window B w step turn
    obtain ⟨k,hk,lo,hi⟩ := nextPower (d+1) (by omega)
    exact ⟨k,hk,lift i d hd close inj noChord _ (by omega) hi⟩
  · exact residual V G ne reg square (Classical.not_forall.mp allPorts)

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R5
