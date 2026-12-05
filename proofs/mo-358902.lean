import OMAStatements.S_mo_358902
import Mathlib
namespace OMA.S_mo_358902
open Finset

def LL {V : Type} [Fintype V] (f : V → ℕ) (c : V → V → ℤ) : ℤ :=
  ∑ x, ∑ y, if f x < f y then c x y else 0

lemma LL_add {V : Type} [Fintype V] (f : V → ℕ) (p q : V → V → ℤ) :
    LL f (fun x y => p x y + q x y) = LL f p + LL f q := by
  unfold LL
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

lemma dsum {V : Type} [Fintype V] [DecidableEq V] (a b : V) (c : ℤ) :
    ∑ x, ∑ y, (if x = a ∧ y = b then c else 0) = c := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  · intro x _ hx; simp [hx]
  · simp

lemma LL_ec {V : Type} [Fintype V] [DecidableEq V] (f : V → ℕ) (hf : Function.Injective f)
    (a b : V) (h : a ≠ b) : Odd (LL f (edgeChain a b)) := by
  unfold LL edgeChain
  have : ∀ x y : V, (if f x < f y then ((if x = a ∧ y = b then (1:ℤ) else 0) - (if x = b ∧ y = a then 1 else 0)) else 0)
      = (if x = a ∧ y = b then (if f a < f b then 1 else 0) else 0) - (if x = b ∧ y = a then (if f b < f a then 1 else 0) else 0) := by
    intro x y
    by_cases h1 : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := h1
      simp [h]
    · by_cases h2 : x = b ∧ y = a
      · obtain ⟨rfl, rfl⟩ := h2
        simp [h, h.symm]
        split_ifs <;> simp
      · simp [h1, h2]
  simp only [this]
  simp only [Finset.sum_sub_distrib]
  rw [dsum a b (if f a < f b then (1:ℤ) else 0), dsum b a (if f b < f a then (1:ℤ) else 0)]
  have hne : f a ≠ f b := fun e => h (hf e)
  rcases lt_or_gt_of_ne hne with h3 | h3
  · simp [h3, not_lt.2 h3.le]
  · simp [h3, not_lt.2 h3.le]

lemma bd_ec {V : Type} [Fintype V] [DecidableEq V] (a b v : V) :
    ∑ x, edgeChain a b x v = (if v = b then 1 else 0) - (if v = a then 1 else 0) := by
  unfold edgeChain
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and, eq_comm]

lemma ec_anti {V : Type} [DecidableEq V] (a b x y : V) :
    edgeChain a b x y = - edgeChain a b y x := by
  unfold edgeChain
  by_cases p : x = a ∧ y = b <;> by_cases q : x = b ∧ y = a <;> simp [p, q, and_comm] <;>
    first | omega | (obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q; simp [p1, p2] at q1 q2; simp_all)

lemma wc_props {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) :
    (∀ x y, ¬ G.Adj x y → walkChain w x y = 0) ∧ (∀ x y, walkChain w x y = - walkChain w y x) ∧
    (∀ z, ∑ x, walkChain w x z = (if z = v then 1 else 0) - (if z = u then 1 else 0)) := by
  induction w with
  | nil => simp [walkChain]
  | @cons a b c h w ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      have : ¬ (x = a ∧ y = b) := fun e => hxy (e.1 ▸ e.2 ▸ h)
      have h2 : ¬ (x = b ∧ y = a) := fun e => hxy (e.1 ▸ e.2 ▸ h.symm)
      simp [walkChain, edgeChain, this, h2, i1 x y hxy]
    · intro x y
      have e : edgeChain a b x y = - edgeChain a b y x := ec_anti a b x y
      simp only [walkChain]
      rw [e, i2 x y]; ring
    · intro z
      simp only [walkChain, Finset.sum_add_distrib, i3, bd_ec]
      ring

lemma LL_wc {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (f : V → ℕ)
    (hf : Function.Injective f) {u v : V} (w : G.Walk u v) :
    Even (LL f (walkChain w) + w.length) := by
  induction w with
  | nil => simp [LL, walkChain]
  | @cons a b c h w ih =>
    have : walkChain (SimpleGraph.Walk.cons h w) = fun x y => edgeChain a b x y + walkChain w x y := rfl
    rw [this, LL_add, SimpleGraph.Walk.length_cons]
    have := LL_ec f hf a b h.ne
    obtain ⟨k, hk⟩ := this
    obtain ⟨m, hm⟩ := ih
    exact ⟨k + m + 1, by push_cast; omega⟩

lemma LL_sum {V F : Type} [Fintype V] [Fintype F] (f : V → ℕ) (α : F → ℤ) (g : F → V → V → ℤ) :
    LL f (fun u v => ∑ i, α i * g i u v) = ∑ i, α i * LL f (g i) := by
  unfold LL
  have : ∀ x y : V, (if f x < f y then ∑ i, α i * g i x y else 0)
      = ∑ i, α i * (if f x < f y then g i x y else 0) := by
    intro x y; split_ifs <;> simp
  simp only [this]
  simp_rw [Finset.mul_sum]
  have h2 : ∀ x : V, ∑ y : V, ∑ i : F, α i * (if f x < f y then g i x y else 0)
      = ∑ i : F, ∑ y : V, α i * (if f x < f y then g i x y else 0) := fun x => Finset.sum_comm
  simp_rw [h2]
  exact Finset.sum_comm

theorem sol : type_of% @main := by
  intro V F _ _ _ G fb fc hcyc hH
  constructor
  · rintro ⟨col⟩ f
    have key : ∀ {u v : V} (w : G.Walk u v), (Even w.length ↔ col u = col v) := by
      intro u v w
      induction w with
      | nil => simp
      | @cons a b c h w ih =>
        have := col.valid h
        rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih]
        revert this
        generalize col a = p; generalize col b = q; generalize col c = r
        revert p q r; decide
    exact (key _).2 rfl
  · intro hev
    let f := Fintype.equivFin V
    have hf : Function.Injective (fun x => (f x : ℕ)) := fun x y e => f.injective (Fin.ext e)
    have hloop : ∀ (u : V) (w : G.Walk u u), Even w.length := by
      intro u w
      obtain ⟨i1, i2, i3⟩ := wc_props w
      obtain ⟨α, hα⟩ := hH _ ⟨i1, i2⟩ (fun v => by simp [bdry1, i3])
      have e1 : walkChain w = fun u v => ∑ i, α i * walkChain (fc i) u v := by
        funext x y; exact hα x y
      have := LL_sum (fun x => (f x : ℕ)) α (fun i => walkChain (fc i))
      rw [← e1] at this
      have hw := LL_wc _ hf w
      have hd : (2:ℤ) ∣ ∑ i, α i * LL (fun x => (f x : ℕ)) (walkChain (fc i)) := by
        refine Finset.dvd_sum fun i _ => ?_
        have h1 := LL_wc _ hf (fc i)
        have h2 := hev i
        obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h2
        exact Dvd.dvd.mul_left ⟨a - b, by omega⟩ _
      rw [← this] at hd
      obtain ⟨a, ha⟩ := hw
      obtain ⟨b, hb⟩ := hd
      exact ⟨(a - b).toNat, by omega⟩
    exact (SimpleGraph.two_colorable_iff_forall_loop_even).2 hloop
end OMA.S_mo_358902
theorem OMA.solution : type_of% @OMA.S_mo_358902.main := OMA.S_mo_358902.sol
