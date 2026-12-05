import OMAStatements.S_mo_90115
import Mathlib

namespace OMA.S_mo_90115

open Equiv

private abbrev V := Fin 6

private def roundMatching (t : Fin 5) : Perm V :=
  swap 5 t.castSucc * (swap (t + 1).castSucc (t - 1).castSucc *
    swap (t + 2).castSucc (t - 2).castSucc)

private def basePentad : Finset (Perm V) :=
  Finset.univ.image roundMatching

private def move (g : Perm V) (s : Finset (Perm V)) : Finset (Perm V) :=
  s.image (fun h => g * h * g⁻¹)

private theorem one_move (s : Finset (Perm V)) : move 1 s = s := by
  simp [move]

private theorem mul_move (g h : Perm V) (s : Finset (Perm V)) :
    move (g * h) s = move g (move h s) := by
  simp only [move, Finset.image_image, mul_inv_rev]
  apply congrArg (fun f : Perm V → Perm V => s.image f)
  funext x
  simp only [Function.comp_apply, mul_assoc]

private def pentad (i : V) : Finset (Perm V) :=
  move (swap 5 i) basePentad

-- The swaps at vertex 5 generate the symmetric group.
private theorem star_induction {P : Perm V → Prop} (g : Perm V) (hone : P 1)
    (hmul : ∀ g h, P g → P h → P (g * h))
    (hstar : ∀ t : Fin 5, P (swap 5 t.castSucc)) : P g := by
  let M : Submonoid (Perm V) :=
    { carrier := {g | P g}, one_mem' := hone, mul_mem' := hmul _ _ }
  have hstar' (x : V) : swap 5 x ∈ M := by
    refine Fin.lastCases ?_ hstar x
    change swap (5 : V) 5 ∈ M
    rw [swap_self]
    exact M.one_mem
  refine g.swap_induction_on hone fun f x y _ hf => hmul _ f ?_ hf
  exact SubmonoidClass.swap_mem_trans M (by rw [swap_comm]; exact hstar' x) (hstar' y)

-- Conjugation exchanges the roles of the five star swaps and the five matchings.
private theorem star_moves_pentad (t : Fin 5) (i : V) :
    move (swap 5 t.castSucc) (pentad i) = pentad (roundMatching t i) := by
  fin_cases t <;> fin_cases i <;> decide

private theorem matching_moves_pentad (t : Fin 5) (i : V) :
    move (roundMatching t) (pentad i) = pentad (swap 5 t.castSucc i) := by
  fin_cases t <;> fin_cases i <;> decide

private theorem maps_pentad (g : Perm V) (i : V) :
    move g (pentad i) ∈ Set.range pentad := by
  induction g using star_induction generalizing i with
  | hone => exact ⟨i, (one_move _).symm⟩
  | hmul g h hg hh =>
      obtain ⟨j, hj⟩ := hh i
      obtain ⟨k, hk⟩ := hg j
      exact ⟨k, by rw [mul_move, ← hj, ← hk]⟩
  | hstar t => exact ⟨_, (star_moves_pentad t i).symm⟩

private theorem pentad_injective : Function.Injective pentad := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

noncomputable section

private def pentadEquiv : V ≃ Set.range pentad :=
  Equiv.ofInjective pentad pentad_injective

private def act (g : Perm V) (i : V) : V :=
  pentadEquiv.symm ⟨move g (pentad i), maps_pentad g i⟩

private theorem act_spec (g : Perm V) (i : V) :
    pentad (act g i) = move g (pentad i) :=
  congrArg Subtype.val (pentadEquiv.apply_symm_apply ⟨move g (pentad i), maps_pentad g i⟩)

private def actEquiv (g : Perm V) : V ≃ V where
  toFun := act g
  invFun := act g⁻¹
  left_inv i := by
    apply pentad_injective
    rw [act_spec, act_spec, ← mul_move]
    rw [inv_mul_cancel, one_move]
  right_inv i := by
    apply pentad_injective
    rw [act_spec, act_spec, ← mul_move]
    rw [mul_inv_cancel, one_move]

private def actionHom : Perm V →* Perm V where
  toFun g := actEquiv g
  map_one' := by
    apply Perm.ext
    intro i
    change act 1 i = i
    apply pentad_injective
    rw [act_spec, one_move]
  map_mul' g h := by
    apply Perm.ext
    intro i
    change act (g * h) i = act g (act h i)
    apply pentad_injective
    rw [act_spec, act_spec, act_spec, mul_move]

private theorem actionHom_spec (g : Perm V) (i : V) :
    pentad (actionHom g i) = move g (pentad i) := act_spec g i

private def gSwap : Perm V := swap 0 1
private def gCycle : Perm V := swap 0 1 * swap 1 2
private def imageSwap : Perm V := swap 0 4 * swap 1 2 * swap 3 5
private def imageCycle : Perm V := (swap 0 2 * swap 2 5) * (swap 1 4 * swap 4 3)

private theorem action_swap : actionHom gSwap = imageSwap := by
  apply Perm.ext
  intro i
  apply pentad_injective
  rw [actionHom_spec]
  fin_cases i <;> decide

private theorem action_cycle : actionHom gCycle = imageCycle := by
  apply Perm.ext
  intro i
  apply pentad_injective
  rw [actionHom_spec]
  fin_cases i <;> decide

private theorem actionHom_involutive : Function.Involutive actionHom := by
  intro g
  induction g using star_induction with
  | hone => simp
  | hmul g h hg hh => rw [map_mul, map_mul, hg, hh]
  | hstar t =>
      have hstar : actionHom (swap 5 t.castSucc) = roundMatching t := by
        exact Perm.ext fun i => pentad_injective
          ((actionHom_spec _ i).trans (star_moves_pentad t i))
      rw [hstar]
      exact Perm.ext fun i => pentad_injective
        ((actionHom_spec _ i).trans (matching_moves_pentad t i))

private def outer : Perm V ≃* Perm V :=
  MulEquiv.ofBijective actionHom actionHom_involutive.bijective

private def classEquiv {n : ℕ} (f : Perm (Fin n) ≃* Perm (Fin n)) : Class n ≃ Class n where
  toFun := ConjClasses.map f.toMonoidHom
  invFun := ConjClasses.map f.symm.toMonoidHom
  left_inv a := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep a
    change ConjClasses.mk (f.symm (f g)) = ConjClasses.mk g
    rw [f.symm_apply_apply]
  right_inv a := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep a
    change ConjClasses.mk (f (f.symm g)) = ConjClasses.mk g
    rw [f.apply_symm_apply]

private theorem classEquiv_mk {n : ℕ} (f : Perm (Fin n) ≃* Perm (Fin n)) (g : Perm (Fin n)) :
    classEquiv f (ConjClasses.mk g) = ConjClasses.mk (f g) := rfl

private theorem coefficient_preserved {n : ℕ} (f : Perm (Fin n) ≃* Perm (Fin n))
    (a b c : Class n) :
    coefficient n (classEquiv f a) (classEquiv f b) (classEquiv f c) =
      coefficient n a b c := by
  classical
  have hsize : classSize n c = classSize n (classEquiv f c) := by
    unfold classSize
    apply Finset.card_equiv f.toEquiv
    intro g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ConjClasses.mk g = c ↔ ConjClasses.mk (f g) = classEquiv f c
    rw [← classEquiv_mk f g]
    exact (classEquiv f).injective.eq_iff.symm
  unfold coefficient
  rw [← hsize]
  congr 1
  symm
  apply Finset.card_equiv (Equiv.prodCongr f.toEquiv f.toEquiv)
  intro gh
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (ConjClasses.mk gh.1 = a ∧ ConjClasses.mk gh.2 = b ∧
      ConjClasses.mk (gh.1 * gh.2) = c) ↔
    (ConjClasses.mk (f gh.1) = classEquiv f a ∧ ConjClasses.mk (f gh.2) = classEquiv f b ∧
      ConjClasses.mk (f gh.1 * f gh.2) = classEquiv f c)
  simp only [← map_mul f, ← classEquiv_mk f, (classEquiv f).injective.eq_iff]

private theorem trace_preserved {n : ℕ} (f : Perm (Fin n) ≃* Perm (Fin n)) (a : Class n) :
    classTrace n (classEquiv f a) = classTrace n a := by
  have hone : classEquiv f 1 = 1 := by
    change ConjClasses.mk (f 1) = ConjClasses.mk 1
    rw [map_one]
  have heq : classEquiv f a = 1 ↔ a = 1 := by
    constructor
    · intro h
      exact (classEquiv f).injective (h.trans hone.symm)
    · rintro rfl
      exact hone
  by_cases ha : a = 1
  · simp only [classTrace, if_pos ha, if_pos (heq.mpr ha)]
  · simp only [classTrace, if_neg ha, if_neg (ha ∘ heq.mp)]

private theorem parts_swap : parts 6 (ConjClasses.mk gSwap) = ([2, 1, 1, 1, 1] : Multiset ℕ) := by
  change gSwap.partition.parts = _
  decide

private theorem parts_cycle : parts 6 (ConjClasses.mk gCycle) = ([3, 1, 1, 1] : Multiset ℕ) := by
  change gCycle.partition.parts = _
  decide

private theorem parts_image_swap :
    parts 6 (ConjClasses.mk imageSwap) = ([2, 2, 2] : Multiset ℕ) := by
  change imageSwap.partition.parts = _
  decide

private theorem parts_image_cycle :
    parts 6 (ConjClasses.mk imageCycle) = ([3, 3] : Multiset ℕ) := by
  change imageCycle.partition.parts = _
  decide

private theorem uniform_sum (s : Multiset ℕ) (k : ℕ) (hs : ∀ x ∈ s, x = k) :
    s.sum = k * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a = k := hs a (by simp)
    have hrest : ∀ x ∈ s, x = k := fun x hx => hs x (by simp [hx])
    simp [ha, ih hrest, Nat.mul_succ, Nat.add_comm]

private theorem three_not_sum_of_twos :
    ¬ Refines ([2, 2, 2] : Multiset ℕ) ([3, 3] : Multiset ℕ) := by
  rintro ⟨blocks, hparts, hsums⟩
  have hmem : 3 ∈ blocks.map Multiset.sum := by rw [hsums]; simp
  obtain ⟨block, hblock, hsum⟩ := Multiset.mem_map.mp hmem
  have hall : ∀ x ∈ block, x = 2 := by
    intro x hx
    have h : x ∈ blocks.join := Multiset.mem_join.mpr ⟨block, hblock, hx⟩
    rw [hparts] at h
    simpa using h
  have h := uniform_sum block 2 hall
  omega

end

end OMA.S_mo_90115

open OMA.S_mo_90115

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90115.main) := by
  intro h
  have hiff := h 6 (classEquiv outer) (coefficient_preserved outer) (trace_preserved outer)
    (ConjClasses.mk gSwap) (ConjClasses.mk gCycle)
  have hs : outer gSwap = imageSwap := action_swap
  have hc : outer gCycle = imageCycle := action_cycle
  rw [classEquiv_mk, classEquiv_mk, hs, hc, parts_swap, parts_cycle, parts_image_swap,
    parts_image_cycle] at hiff
  apply three_not_sum_of_twos
  apply hiff.mpr
  refine ⟨[([2, 1] : Multiset ℕ), [1], [1], [1]], ?_, ?_⟩ <;> decide
