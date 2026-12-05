import Mathlib
/-! # Explicit examples of E-infinity operads
https://mathoverflow.net/questions/238296

The simplicial countable-set injection operad. An operation in simplicial
 degree d and finite arity I is a tuple of d+1 injections I × ℕ → ℕ.
Restriction along maps of vertices includes the simplicial operators. The
aritywise homotopy below restricts, on monotone maps into the two-element
chain, to a simplicial homotopy from the identity to a constant.
-/
namespace OMA.S_mo_238296
abbrev Op (I : Type) := (I × ℕ) ↪ ℕ
abbrev X (I : Type) (n : ℕ) := Fin n → Op I
def unit : Op Unit := ⟨Prod.snd, fun _ _ h => Prod.ext (Subsingleton.elim ..) h⟩
def comp {I : Type} {J : I → Type} (a : Op I) (b : (i : I) → Op (J i)) : Op (Sigma J) :=
  ⟨fun x => a (x.1.1, b x.1.1 (x.1.2,x.2)), by
    rintro ⟨⟨i,j⟩,u⟩ ⟨⟨k,l⟩,v⟩ h
    change a (i,b i (j,u)) = a (k,b k (l,v)) at h
    obtain ⟨r,s⟩ := Prod.mk.inj (a.injective h)
    subst k
    obtain ⟨r,s⟩ := Prod.mk.inj ((b i).injective s)
    subst_vars
    rfl⟩
def relabel {I K : Type} (f : K ≃ I) (a : Op I) : Op K :=
  ⟨fun x => a (f x.1,x.2), fun x y h =>
    let e : (f x.1,x.2) = (f y.1,y.2) := a.injective h
    Prod.ext (f.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2⟩
def pull {n m : ℕ} {A : Type} (f : Fin m → Fin n) (x : Fin n → A) : Fin m → A := x ∘ f
def substX {I : Type} {J : I → Type} {n : ℕ} (a : X I n) (b : ∀ i, X (J i) n) : X (Sigma J) n :=
  fun t => comp (a t) (fun i => b i t)
def H {I : Type} {n : ℕ} (c : Op I) (x : X I n) (p : Fin n → Fin 2) : X I n :=
  fun t => if p t = 0 then x t else c

theorem main :
  (∀ (I : Type) [Fintype I], ∃ c : Op I, ∀ (n : ℕ) (x : X I n),
    H c x (fun _ => 0) = x ∧ H c x (fun _ => 1) = (fun _ => c) ∧
    ∀ (m : ℕ) (f : Fin m → Fin n) (p : Fin n → Fin 2), pull f (H c x p) = H c (pull f x) (pull f p)) ∧
  (∀ (I : Type) (n : ℕ) (x : X I (n+1)) (f : I ≃ I), (∀ t, relabel f (x t) = x t) → f = Equiv.refl I) ∧
  (∀ (I : Type) (J : I → Type) (m n : ℕ) (f : Fin m → Fin n) (a : X I n) (b : ∀ i, X (J i) n),
    pull f (substX a b) = substX (pull f a) (fun i => pull f (b i))) ∧
  (∀ (I K L : Type) (f : K ≃ I) (g : L ≃ K) (a : Op I),
    relabel (Equiv.refl I) a = a ∧ relabel g (relabel f a) = relabel (g.trans f) a) ∧
  (∀ (I : Type) (a : Op I) (i : I) (u : ℕ), comp unit (fun _ => a) (⟨(),i⟩,u) = a (i,u) ∧ comp a (fun _ => unit) (⟨i,()⟩,u) = a (i,u)) ∧
  (∀ (I : Type) (J : I → Type) (K : (s : Sigma J) → Type) (a : Op I) (b : ∀ i, Op (J i)) (c : ∀ s, Op (K s)) (i : I) (j : J i) (k : K ⟨i,j⟩) (u : ℕ),
    comp (comp a b) c (⟨⟨i,j⟩,k⟩,u) = comp a (fun i => comp (b i) (fun j => c ⟨i,j⟩)) (⟨i,⟨j,k⟩⟩,u)) ∧
  (∀ (I L : Type) (J : I → Type) (M : L → Type) (f : L ≃ I) (g : ∀ l, M l ≃ J (f l)) (a : Op I) (b : ∀ i, Op (J i)) (l : L) (m : M l) (u : ℕ),
    comp (relabel f a) (fun l => relabel (g l) (b (f l))) (⟨l,m⟩,u) = comp a b (⟨f l,g l m⟩,u)) := by sorry
end OMA.S_mo_238296
