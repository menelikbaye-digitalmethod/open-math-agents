import OMAStatements.S_mo_309222

namespace OMA.PowerSetPaths

open OMA.S_mo_309222

universe u

private def edge {X : Type u} (h : Set (Set (Set X))) (x y : X) : Prop :=
  {s : Set X | x ∈ s ∧ y ∉ s} ∈ h

private def path {X : Type u} (h : Set (Set (Set X))) (q : Set (Set X)) :
    ℕ → X → Prop
  | 0, _ => True
  | n + 1, x => {y | edge h x y ∧ path h q n y} ∈ q

private def test {X : Type u} (h : Set (Set (Set X))) (q : Set (Set X)) (n : ℕ) :=
  {x | path h q n x} ∈ q

private theorem pull_path {X Y : Type u} (f : X → Y) (h : OddPow 1 Y)
    (q : EvenPow 1 X) (n : ℕ) (x : X) :
    path (oddMap f 1 h) q n x ↔ path h (evenMap f 1 q) n (f x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change ({y : X | edge (oddMap f 1 h) x y ∧ _} ∈ q) ↔
      (f ⁻¹' {z : Y | edge h (f x) z ∧ _} ∈ q)
    suffices e : {y : X | edge (oddMap f 1 h) x y ∧ path (oddMap f 1 h) q n y} =
        f ⁻¹' {z : Y | edge h (f x) z ∧ path h (evenMap f 1 q) n z} by rw [e]
    ext y
    exact and_congr Iff.rfl (ih y)

private theorem pull_test {X Y : Type u} (f : X → Y) (h : OddPow 1 Y)
    (q : EvenPow 1 X) (n : ℕ) :
    test (oddMap f 1 h) q n ↔ test h (evenMap f 1 q) n := by
  change ({x : X | path (oddMap f 1 h) q n x} ∈ q) ↔
    (f ⁻¹' {y : Y | path h (evenMap f 1 q) n y} ∈ q)
  have e : {x : X | path (oddMap f 1 h) q n x} =
      f ⁻¹' {y : Y | path h (evenMap f 1 q) n y} := by
    ext x
    exact pull_path f h q n x
  rw [e]

private def transform (a : Set ℕ) : OddHom.{u} 1 1 :=
  ⟨fun _ h => {q | ∃ n ∈ a, test h q n ∧ ¬ test h q (n+1)}, by
    intro X Y f h
    ext q
    change (∃ n ∈ a, test (oddMap f 1 h) q n ∧ ¬ test (oddMap f 1 h) q (n+1)) ↔
      ∃ n ∈ a, test h (evenMap f 1 q) n ∧ ¬ test h (evenMap f 1 q) (n+1)
    exact exists_congr fun n => and_congr_right fun _ =>
      and_congr (pull_test f h q n) (not_congr (pull_test f h q (n+1)))⟩

private abbrev N := ULift.{u} ℕ

private def orderCode : OddPow 1 N.{u} :=
  {t | ∃ n : ℕ, {x : N | n ≤ x.down} ∈ t}

private def quant (k : ℕ) : EvenPow 1 N.{u} :=
  {s | ∃ x : N, x.down < k ∧ x ∈ s}

private theorem edge_order (x y : N.{u}) : edge orderCode x y ↔ y.down < x.down := by
  change (∃ n : ℕ, n ≤ x.down ∧ ¬ n ≤ y.down) ↔ _
  constructor
  · rintro ⟨n, hn, hy⟩
    omega
  · intro h
    exact ⟨x.down, le_rfl, Nat.not_le_of_lt h⟩

private theorem path_order (n k : ℕ) (x : N.{u}) :
    path orderCode (quant k) n x ↔ n ≤ x.down ∧ n ≤ k := by
  induction n generalizing x with
  | zero => simp [path]
  | succ n ih =>
    change (∃ y : N, y.down < k ∧ edge orderCode x y ∧ path orderCode (quant k) n y) ↔ _
    constructor
    · rintro ⟨y, hy, he, hp⟩
      have hyx := (edge_order x y).mp he
      have hn := ((ih y).mp hp).1
      omega
    · rintro ⟨hx, hk⟩
      exact ⟨ULift.up n, hk, (edge_order x _).mpr hx,
        (ih (ULift.up n)).mpr ⟨le_rfl, by omega⟩⟩

private theorem test_order (k n : ℕ) : test orderCode.{u} (quant k) n ↔ n < k := by
  change (∃ x : N, x.down < k ∧ path orderCode (quant k) n x) ↔ _
  constructor
  · rintro ⟨x, hx, hp⟩
    exact lt_of_le_of_lt ((path_order n k x).mp hp).1 hx
  · intro hn
    exact ⟨ULift.up n, hn, (path_order n k _).mpr ⟨le_rfl, hn.le⟩⟩

private theorem detect (a : Set ℕ) (k : ℕ) :
    quant (k+1) ∈ (transform.{u} a).val N orderCode ↔ k ∈ a := by
  change (∃ n ∈ a, test orderCode (quant (k+1)) n ∧ ¬ test orderCode (quant (k+1)) (n+1)) ↔ _
  constructor
  · rintro ⟨n, ha, h1, h2⟩
    have h₁ := (test_order.{u} (k+1) n).mp h1
    have h₂ := mt (test_order.{u} (k+1) (n+1)).mpr h2
    have : n = k := by omega
    simpa [this] using ha
  · intro ha
    exact ⟨k, ha, (test_order _ _).mpr (Nat.lt_succ_self k),
      mt (test_order _ _).mp (lt_irrefl _)⟩

private def chainEmbedding (k : ℕ) (x : ULift.{u} (Fin (k+1))) : N.{u} :=
  ULift.up x.down.val

private def nonemptyQuant (k : ℕ) : EvenPow 1 (ULift.{u} (Fin (k+1))) :=
  {s | s.Nonempty}

private theorem chainQuant (k : ℕ) :
    evenMap (chainEmbedding.{u} k) 1 (nonemptyQuant.{u} k) = quant (k+1) := by
  ext s
  change ((chainEmbedding.{u} k) ⁻¹' s).Nonempty ↔ ∃ x : N, x.down < k+1 ∧ x ∈ s
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨chainEmbedding k x, x.down.isLt, hx⟩
  · rintro ⟨x, hx, hm⟩
    exact ⟨ULift.up ⟨x.down, hx⟩, by simpa [chainEmbedding] using hm⟩

private theorem finite_detect (a : Set ℕ) (k : ℕ) :
    nonemptyQuant.{u} k ∈ (transform.{u} a).val (ULift.{u} (Fin (k+1)))
      (oddMap (chainEmbedding.{u} k) 1 orderCode) ↔ k ∈ a := by
  rw [(transform.{u} a).property _ _ (chainEmbedding.{u} k) orderCode]
  change evenMap (chainEmbedding.{u} k) 1 (nonemptyQuant.{u} k) ∈
    (transform.{u} a).val N orderCode ↔ k ∈ a
  rw [chainQuant]
  exact detect a k

theorem injective_transform : Function.Injective transform.{u} := by
  intro a b hab
  ext k
  rw [← finite_detect.{u} a k, hab, finite_detect]

end OMA.PowerSetPaths

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309222.main) := by
  intro h
  haveI := (h 1 1).2
  haveI := Finite.of_injective _ OMA.PowerSetPaths.injective_transform
  exact not_finite (Set ℕ)
