import OMAStatements.S_mo_131399
import Mathlib

open OMA.S_mo_131399
universe u

private def assemble {R : Type u} [Ring R] {E B : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup B] [Module R B] (p : E →ₗ[R] B) (s : B →ₗ[R] E)
    (hs : ∀ b, p (s b) = b) : FiberGroup p where
  zero := s
  add := (LinearMap.fst R E E + LinearMap.snd R E E - (s.comp (p.comp (LinearMap.fst R E E)))).comp (fibers p).subtype
  neg := s.comp p + s.comp p - LinearMap.id
  over_zero := hs
  over_add t := by
    have ht : p t.val.1 = p t.val.2 := sub_eq_zero.mp t.property
    change p (t.val.1 + t.val.2 - s (p t.val.1)) = p t.val.1
    rw [map_sub, map_add, hs, ← ht]; abel
  over_neg x := by
    change p (s (p x) + s (p x) - x) = p x
    rw [map_sub, map_add, hs]; abel
  left_unit x := by
    change s (p x) + x - s (p (s (p x))) = x
    rw [hs]; abel
  right_unit x := by
    change x + s (p x) - s (p x) = x
    abel
  assoc t v h := by
    have ht : p t.val.1 = p t.val.2 := sub_eq_zero.mp t.property
    change t.val.1 + t.val.2 - s (p t.val.1) + v.val.2 -
      s (p (t.val.1 + t.val.2 - s (p t.val.1))) =
      t.val.1 + (v.val.1 + v.val.2 - s (p v.val.1)) - s (p t.val.1)
    rw [map_sub, map_add, hs, ← h, ← ht]
    simp
    abel
  comm t := by
    have ht : p t.val.1 = p t.val.2 := sub_eq_zero.mp t.property
    change t.val.2 + t.val.1 - s (p t.val.2) = t.val.1 + t.val.2 - s (p t.val.1)
    rw [← ht, add_comm t.val.2 t.val.1]
  inverse x := by
    change x + (s (p x) + s (p x) - x) - s (p x) = s (p x)
    abel

private def chain {E : ℕ → Type*} [∀ n, AddCommGroup (E n)]
    (s : ∀ n, E n → E (n+1)) (b : E 0) (k : ∀ n, E (n+1)) : ∀ n, E n
  | 0 => b
  | n+1 => s n (chain s b k n) + k n

theorem OMA.solution : type_of% @OMA.S_mo_131399.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro E B _ _ _ _ p
    constructor
    · intro g
      have ha : ∀ t : fibers p, g.add t = t.val.1 + t.val.2 - g.zero (p t.val.1) := by
        intro t
        have ht : p t.val.1 = p t.val.2 := sub_eq_zero.mp t.property
        let a : fibers p := ⟨(t.val.1, g.zero (p t.val.1)), sub_eq_zero.mpr (g.over_zero _).symm⟩
        let b : fibers p := ⟨(g.zero (p t.val.2), t.val.2), sub_eq_zero.mpr (g.over_zero _)⟩
        let c : fibers p := ⟨(g.zero (p t.val.1), g.zero (p t.val.1)), sub_eq_zero.mpr rfl⟩
        have hc : g.add c = g.zero (p t.val.1) := by
          have h := g.right_unit (g.zero (p t.val.1))
          convert h using 2
          apply Subtype.ext
          change (g.zero (p t.val.1), g.zero (p t.val.1)) =
            (g.zero (p t.val.1), g.zero (p (g.zero (p t.val.1))))
          rw [g.over_zero]
        have he : t = a + b - c := by
          apply Subtype.ext
          change t.val = (t.val.1 + g.zero (p t.val.2) - g.zero (p t.val.1),
            g.zero (p t.val.1) + t.val.2 - g.zero (p t.val.1))
          rw [← ht]; apply Prod.ext <;> dsimp <;> abel
        calc
          g.add t = g.add a + g.add b - g.add c := by conv_lhs => rw [he, map_sub, map_add]
          _ = _ := by rw [g.right_unit t.val.1, g.left_unit t.val.2, hc]
      refine ⟨ha, ?_⟩
      intro x
      have h := ha ⟨(x, g.neg x), sub_eq_zero.mpr (g.over_neg x).symm⟩
      rw [g.inverse] at h
      change g.zero (p x) = x + g.neg x - g.zero (p x) at h
      calc
        g.neg x = (x + g.neg x - g.zero (p x)) + g.zero (p x) - x := by abel
        _ = _ := by rw [← h]
    · intro s hs
      refine ⟨⟨assemble p s hs, rfl⟩, ?_⟩
      let F : E →ₗ[R] B × p.ker := p.prod ((LinearMap.id - s.comp p).codRestrict p.ker (fun x => by
        change p (x - s (p x)) = 0
        rw [map_sub, hs, sub_self]))
      refine ⟨{ F with invFun := fun y => s y.1 + y.2.val
                       left_inv := ?_, right_inv := ?_ }, fun _ => rfl, ?_⟩
      · intro x
        change s (p x) + (x - s (p x)) = x
        abel
      · intro y
        have h : p (s y.1 + y.2.val) = y.1 := by
          rw [map_add, hs, y.2.property, add_zero]
        apply Prod.ext
        · exact h
        · apply Subtype.ext
          change s y.1 + y.2.val - s (p (s y.1 + y.2.val)) = y.2.val
          rw [h]; abel
      · intro b
        apply Prod.ext
        · exact hs b
        · apply Subtype.ext
          change s b - s (p (s b)) = 0
          rw [hs, sub_self]
  · intro K L B _ _ _ _ _ _
    refine ⟨{ toFun := fun f => ⟨(LinearMap.fst R B K).prod (f.comp (LinearMap.snd R B K)),
                      fun _ => rfl, fun b => by change (b, f 0) = (b, 0); rw [map_zero]⟩
              invFun := fun f => (LinearMap.snd R B L).comp (f.val.comp (LinearMap.inr R B K))
              left_inv := fun f => by apply LinearMap.ext; intro x; rfl
              right_inv := ?_ }, fun _ _ => rfl⟩
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (x.1, (f.val (0, x.2)).2) = f.val x
    have h : f.val (x.1, 0) + f.val (0, x.2) = f.val x := by
      rw [← map_add]; congr 1; apply Prod.ext <;> simp
    rw [f.property.2] at h
    exact Prod.ext (f.property.1 x).symm (by simpa using congrArg Prod.snd h)
  · intro E _ _ p s hs
    let F : compatible p → E 0 × (∀ n, LinearMap.ker (p n)) :=
      fun x => (x.val 0, fun n => ⟨x.val (n+1) - s n (x.val n), by
        change p n (x.val (n+1) - s n (x.val n)) = 0
        rw [map_sub, x.property n, hs, sub_self]⟩)
    let G : E 0 × (∀ n, LinearMap.ker (p n)) → compatible p :=
      fun y => ⟨chain (fun n => s n) y.1 (fun n => (y.2 n).val), fun n => by
        change p n (chain (fun n => s n) y.1 (fun n => (y.2 n).val) (n+1)) = _
        rw [chain, map_add, hs, (y.2 n).property, add_zero]⟩
    refine ⟨{ toFun := F, invFun := G, left_inv := ?_, right_inv := ?_, map_add' := ?_, map_smul' := ?_ }, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    · intro x y
      apply Prod.ext
      · rfl
      · funext n
        apply Subtype.ext
        change x.val (n+1) + y.val (n+1) - s n (x.val n + y.val n) =
          (x.val (n+1) - s n (x.val n)) + (y.val (n+1) - s n (y.val n))
        rw [map_add]; abel
    · intro r x
      apply Prod.ext
      · rfl
      · funext n
        apply Subtype.ext
        change r • x.val (n+1) - s n (r • x.val n) = r • (x.val (n+1) - s n (x.val n))
        rw [map_smul, smul_sub]
    · intro x
      apply Subtype.ext
      funext n
      induction n with
      | zero => rfl
      | succ n ih =>
        change s n ((G (F x)).val n) + (x.val (n+1) - s n (x.val n)) = x.val (n+1)
        rw [ih]; abel
    · intro y
      apply Prod.ext
      · rfl
      · funext n
        apply Subtype.ext
        change s n ((G y).val n) + (y.2 n).val - s n ((G y).val n) = (y.2 n).val
        abel
